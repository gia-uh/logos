"""Provenance for completed historical algorithm contributions.

These inputs carry the original evidence identity. A hash match alone
establishes the external association, and checking requires elaboration.
"""
from dataclasses import dataclass
from hashlib import sha256
from pathlib import Path


SAVINGS_REVISION = "7d9d576cfda438c2cf5e4693b6ca43d5f34c0a03"
SAVINGS_ENTRY = "savings_merge"
SAVINGS_SOURCE_SHA256 = "16b1d22cbdb1d2e53f06f97e29a7f9fd6dd1d856ac8cf696bdf76286071f44e2"
SAVINGS_PROOF_SHA256 = "f5852a6e8ffa34691918555843ac1a409b8a114b4ea24bce0b011624ac79bee0"
SAVINGS_TARGET_SHA256 = "b6e88d5215d49cefcd728976f2cb4216ce21224fa2ce7e89a7f6748c33abe2a2"

# Both families are defined in logos/_panel_count.py at SAVINGS_REVISION.
PANEL_THRESHOLD_LEMMAS = (
    "panel_weight_zero",
    "panel_weight_one",
    "panel_prefix_extend",
    "panel_prefix_advance",
    "panel_position_le",
    "panel_row_stop",
    "panel_outer_step",
)


@dataclass(frozen=True)
class _SavingsInput:
    source: bytes
    proof: bytes
    entry: str = SAVINGS_ENTRY


def _savings_input(source: Path, proof: Path) -> _SavingsInput:
    """Require the exact source module and evidence of the frozen receipt."""
    source_bytes = source.read_bytes()
    if sha256(source_bytes).hexdigest() != SAVINGS_SOURCE_SHA256:
        raise ValueError("savings source digest differs from the frozen receipt")
    proof_bytes = proof.read_bytes()
    if sha256(proof_bytes).hexdigest() != SAVINGS_PROOF_SHA256:
        raise ValueError("savings proof digest differs from the frozen receipt")
    return _SavingsInput(source_bytes, proof_bytes)
