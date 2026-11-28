"""Exercise the freeze gate from a base checkout against actual Git commits."""
from pathlib import Path
import os
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

import freeze
import reconcile


class FreezeControl(unittest.TestCase):
    def test_trusted_base_reads_actual_proposed_commits(self):
        guard = Path(freeze.__file__)
        checker = guard.read_bytes()
        kernel_path = "checker/src/foundation/mod.rs"
        kernel = (guard.parents[2] / kernel_path).read_bytes()
        strict_check = b"strict && !assumptions.is_empty()"
        self.assertEqual(kernel.count(strict_check), 1)
        bypass = kernel.replace(strict_check, b"false && strict && !assumptions.is_empty()")
        with tempfile.TemporaryDirectory() as directory:
            repo = Path(directory)
            env = {
                **os.environ,
                "GIT_AUTHOR_NAME": "Test",
                "GIT_AUTHOR_EMAIL": "test@example.invalid",
                "GIT_COMMITTER_NAME": "Test",
                "GIT_COMMITTER_EMAIL": "test@example.invalid",
                "FOUNDATION_OWNER_ID": "",
                "FOUNDATION_REVIEWER_ID": "",
            }

            def git(*args):
                return subprocess.check_output(["git", *args], cwd=repo, env=env).decode().strip()

            def write(path, data):
                file = repo / path
                file.parent.mkdir(parents=True, exist_ok=True)
                file.write_bytes(data)
                git("add", "--", path)

            def commit(message):
                git("commit", "-qm", message)
                return git("rev-parse", "HEAD")

            def run(head):
                git("checkout", "-q", "--detach", base)
                return subprocess.run(
                    [sys.executable, "checker/foundation/freeze.py", base, head],
                    cwd=repo, env=env, capture_output=True, text=True, check=False,
                )

            git("init", "-q")
            write("checker/foundation/freeze.py", checker)
            write(kernel_path, kernel)
            bridge = "logos/portable.py"
            verifier = (guard.parents[2] / bridge).read_bytes()
            write(bridge, verifier)
            base = commit("trusted base")
            write("logos/domains/ordinary_theorem.py", b"from logos import theorem")
            allowed = run(commit("ordinary theorem"))
            self.assertEqual(allowed.returncode, 0, allowed.stderr)
            print(allowed.stdout.strip())

            write(kernel_path, bypass)
            denied = run(commit("mutated native acceptance"))
            self.assertEqual(denied.returncode, 1)
            self.assertIn("missing distinct trusted owner", denied.stderr)
            print(denied.stderr.strip())

            self.assertIn(b"def verify_artifact(", verifier)
            bridge_bypass = verifier + (
                b"\ndef verify_artifact(artifact, *, strict=False):\n"
                b"    return ProofReceipt(artifact, sha256(artifact).hexdigest())\n"
            )
            # Isolate the bridge bypass from the previous native mutation.
            self.assertEqual(git("rev-parse", "HEAD"), base)
            self.assertEqual((repo / kernel_path).read_bytes(), kernel)
            write(bridge, bridge_bypass)
            bridge_head = commit("bypassed the authoritative checker client")
            self.assertEqual(git("diff", "--name-only", base, bridge_head), bridge)
            denied = run(bridge_head)
            self.assertEqual(denied.returncode, 1)
            self.assertIn("missing distinct trusted owner", denied.stderr)
            print(denied.stderr.strip())

            write(kernel_path, bypass)
            write("checker/foundation/freeze.py", b"raise SystemExit(0)")
            denied = run(commit("mutated native acceptance and disabled guard"))
            self.assertEqual(denied.returncode, 1)
            self.assertIn("proposal edits freeze controls", denied.stderr)
            print(denied.stderr.strip())

    def test_approvals_bind_the_base_head_and_evidence(self):
        base, head, blob = "a" * 40, "b" * 40, "c" * 40
        owners = {"FOUNDATION_OWNER_ID": "10", "FOUNDATION_REVIEWER_ID": "20",
                  "GITHUB_REPOSITORY": "org/repo", "FOUNDATION_PR": "30"}
        pull = '{"head":{"sha":"%s"},"base":{"sha":"%s"},"state":"open","user":{"id":40}}' % (head, base)
        approvals = [
            {"id": 1, "user": {"id": 10}, "commit_id": head, "state": "APPROVED",
             "body": f"Logos foundation: authorize extension {base} {head} {blob}"},
            {"id": 2, "user": {"id": 20}, "commit_id": head, "state": "APPROVED",
             "body": f"Logos foundation: reviewed nonexpressibility {base} {head} {blob}"},
        ]
        with (
            patch.dict(os.environ, owners),
            patch.object(freeze, "git", side_effect=[f"100644 blob {blob}\t{freeze.EVIDENCE}".encode(), b"100"]),
            patch.object(freeze.subprocess, "check_output", return_value=pull.encode()),
            patch.object(freeze, "review_data", return_value=approvals),
        ):
            freeze.authorize(base, head, {freeze.EVIDENCE.encode()})

        approvals.append({**approvals[1], "id": 3, "state": "DISMISSED"})
        with (
            patch.dict(os.environ, owners),
            patch.object(freeze, "git", side_effect=[f"100644 blob {blob}\t{freeze.EVIDENCE}".encode(), b"100"]),
            patch.object(freeze.subprocess, "check_output", return_value=pull.encode()),
            patch.object(freeze, "review_data", return_value=approvals),
            self.assertRaisesRegex(ValueError, "missing current approval to reviewed nonexpressibility"),
        ):
            freeze.authorize(base, head, {freeze.EVIDENCE.encode()})


    def test_reconcile_replaces_a_success_after_dismissal(self):
        base, head = "a" * 40, "b" * 40
        pull = {"state": "open", "base": {"ref": "main", "sha": base}, "head": {"sha": head}}
        status = b'{"statuses":[{"context":"logos/trusted-foundation-freeze","state":"success"}]}'
        with (
            patch.dict(os.environ),
            patch.object(reconcile, "live_pull", return_value=pull),
            patch.object(reconcile, "git", side_effect=[b"", head.encode()]),
            patch.object(reconcile, "check", side_effect=ValueError("review dismissed")),
            patch.object(reconcile, "github", return_value=status),
            patch.object(reconcile, "status") as posted,
        ):
            self.assertFalse(reconcile.reconcile("org/repo", base, 30))
            posted.assert_called_once_with("org/repo", head, "failure")


if __name__ == "__main__":
    unittest.main()
