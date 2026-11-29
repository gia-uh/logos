use serde_json::{Value, json};
use std::{
    io::Write,
    path::Path,
    process::{Command, Output, Stdio},
};

fn fixture(name: &str) -> Value {
    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/foundation")
        .join(format!("{name}.json"));
    serde_json::from_slice(&std::fs::read(path).unwrap()).unwrap()
}

fn run(bytes: &[u8], flags: &[&str]) -> Output {
    let mut child = Command::new(env!("CARGO_BIN_EXE_logos"))
        .current_dir(std::env::temp_dir())
        .args(flags)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    let _ = child.stdin.take().unwrap().write_all(bytes);
    child.wait_with_output().unwrap()
}

fn check(value: &Value, code: i32, diagnostic: &str) -> Value {
    let output = run(
        &serde_json::to_vec(value).unwrap(),
        &["check", "--strict", "--json", "-"],
    );
    assert_eq!(output.status.code(), Some(code), "{output:?}");
    let stream = if code == 1 {
        assert!(output.stdout.is_empty(), "{output:?}");
        &output.stderr
    } else {
        assert!(output.stderr.is_empty(), "{output:?}");
        &output.stdout
    };
    let result: Value = serde_json::from_slice(stream).unwrap();
    assert_eq!(result["protocol_version"], 2, "{result}");
    if code == 1 {
        assert_eq!(result["status"], "error");
        assert!(
            result["error"].as_str().unwrap().contains(diagnostic),
            "{result}"
        );
    }
    result
}

fn global(id: &str) -> Value {
    json!({"tag":"global", "id":id})
}

fn var(index: u32) -> Value {
    json!({"tag":"var", "index":index})
}

fn universe(level: u32) -> Value {
    json!({"tag":"universe", "level":level})
}

fn app(function: Value, argument: Value) -> Value {
    json!({"tag":"app", "function":function, "argument":argument})
}

#[test]
fn constructive_fixtures_and_negative_controls() {
    for name in [
        "dependent-identity",
        "equality-transport",
        "changing-index",
        "unreachable",
    ] {
        let artifact = fixture(name);
        let result = check(&artifact, 0, "");
        assert_eq!(result["status"], "verified");
        assert_eq!(result["assumptions"], json!([]));
        assert_eq!(result["target"], artifact["target"]);
        let inspected = run(
            &serde_json::to_vec(&artifact).unwrap(),
            &["inspect", "--json", "-"],
        );
        assert!(inspected.status.success());
        assert_eq!(
            serde_json::from_slice::<Value>(&inspected.stdout).unwrap(),
            result
        );
    }
    check(&fixture("bad-universe"), 1, "type mismatch");
    check(
        &fixture("bad-positivity"),
        1,
        "only direct recursive fields",
    );
}

#[test]
fn conversion_tracks_written_dependencies_on_both_sides() {
    let mut artifact = fixture("conditional");
    let denial = check(&artifact, 3, "");
    assert_eq!(denial["status"], "policy_denied");
    assert_eq!(denial["unverified_program_ref"], artifact["program_ref"]);
    assert_eq!(
        denial["assumptions"],
        json!([
            {"id":"assumed_nat", "type":global("Nat"), "origin":"Fixture hypothesis"}
        ])
    );
    let normal = run(
        &serde_json::to_vec(&artifact).unwrap(),
        &["check", "--json", "-"],
    );
    assert!(normal.status.success());
    let mut normal: Value = serde_json::from_slice(&normal.stdout).unwrap();
    assert_eq!(normal["status"], "verified");
    normal["status"] = json!("policy_denied");
    assert_eq!(normal, denial);

    // Beta erases the assumption in both variants. The authored dependency
    // still counts, including when it occurs only in the declared type.
    let erased_type = app(
        json!({"tag":"lambda", "domain":global("Nat"), "body":global("Nat")}),
        global("assumed_nat"),
    );
    artifact["declarations"][3]["body"] = global("zero");
    artifact["declarations"][4]["type"] = erased_type.clone();
    check(&artifact, 3, "");
    artifact["declarations"][4]["type"] = global("Nat");
    artifact["declarations"][4]["body"] = app(
        json!({"tag":"lambda", "domain":global("Nat"), "body":global("zero")}),
        global("assumed_nat"),
    );
    check(&artifact, 3, "");

    // Using the family reaches dependencies in the full validated block.
    artifact["declarations"][1]["type"] = universe(0);
    let declarations = artifact["declarations"].as_array_mut().unwrap();
    declarations.truncate(2);
    declarations.push(
        json!({"kind":"inductive","id":"D","sort":0,"parameters":[],"indices":[],
        "constructors":[{"id":"empty","fields":[],"indices":[]},
                        {"id":"stored","fields":[global("assumed_nat")],"indices":[]}],
        "eliminators":[]}),
    );
    declarations
        .push(json!({"kind":"theorem","id":"result","type":global("D"),"body":global("empty")}));
    check(&artifact, 3, "");
}

#[test]
fn scope_sortedness_and_sequential_identity() {
    let mut value = fixture("dependent-identity");
    value["declarations"][0]["body"]["body"]["body"] = var(2);
    check(&value, 1, "out-of-scope");
    value["declarations"][0]["body"]["body"]["body"] = var(1);
    check(&value, 1, "type mismatch");
    value["declarations"][0]["body"] = global("identity");
    check(&value, 1, "unknown or forward global");
    value["declarations"][0]["body"] = global("later");
    let mut later = fixture("dependent-identity")["declarations"][0].clone();
    later["id"] = json!("later");
    value["declarations"].as_array_mut().unwrap().push(later);
    check(&value, 1, "unknown or forward global");
    let mut value = fixture("dependent-identity");
    let duplicate = value["declarations"][0].clone();
    value["declarations"]
        .as_array_mut()
        .unwrap()
        .push(duplicate);
    check(&value, 1, "duplicate global");
    value["declarations"][1]["id"] = json!("invalid_but_unused");
    value["declarations"][1]["type"] = value["declarations"][1]["body"].clone();
    check(&value, 1, "expected a type");
    let mut value = fixture("bad-universe");
    value["declarations"][0]["type"] = universe(u32::MAX);
    check(&value, 1, "universe overflow");
    value["declarations"][0]["type"] = universe(2);
    check(&value, 1, "type mismatch");
}

#[test]
fn inductive_shape_and_elimination() {
    let mut value = fixture("changing-index");
    value["declarations"][2]["constructors"][1]["fields"][2] = universe(0);
    check(&value, 1, "stored field");
    let mut value = fixture("changing-index");
    value["declarations"][2]["constructors"][1]["fields"][1] =
        app(global("Chain"), global("Chain"));
    check(&value, 1, "type mismatch");
    let mut value = fixture("changing-index");
    value["declarations"][2]["constructors"][1]["indices"][0] = global("Chain");
    check(&value, 1, "family occurrence");
    let mut value = fixture("changing-index");
    value["declarations"][2]["indices"][0] = global("Chain");
    check(&value, 1, "unknown or forward global");
    let mut value = fixture("changing-index");
    value["declarations"][2]["eliminators"][0]["sort"] = json!(0);
    check(&value, 1, "type mismatch");
    let mut value = fixture("changing-index");
    value["declarations"][2]["eliminators"][0]["equation"] = json!("forged");
    check(&value, 1, "unknown field");
    let mut value = fixture("changing-index");
    value["declarations"][1]["constructors"][1]["fields"][0] = app(
        app(app(global("Eq"), universe(0)), global("Nat")),
        global("Nat"),
    );
    // At U0 the polymorphic equality parameter requires a small type.
    check(&value, 1, "type mismatch");

    let mut value = fixture("changing-index");
    let mut nested = fixture("unreachable");
    nested["declarations"][1] = json!({"kind":"inductive","id":"F","sort":0,
        "parameters":[],"indices":[universe(0)],
        "constructors":[{"id":"roll","fields":[app(global("F"), app(global("F"), global("Nat")))],
                         "indices":[global("Nat")]}],
        "eliminators":[]});
    check(&nested, 1, "only direct recursive fields");
    nested["declarations"][1]["parameters"] = json!([universe(0)]);
    nested["declarations"][1]["indices"] = json!([]);
    nested["declarations"][1]["constructors"][0]["indices"] = json!([]);
    nested["declarations"][1]["constructors"][0]["fields"] =
        json!([app(global("F"), global("Nat"))]);
    check(&nested, 1, "parameters must be uniform");

    let family = value["declarations"][2].clone();
    let mut helper = fixture("dependent-identity")["declarations"][0].clone();
    helper["kind"] = json!("definition");
    helper["id"] = json!("TypeAlias");
    helper["type"] = json!({"tag":"pi","domain":universe(0),"body":universe(0)});
    helper["body"] = json!({"tag":"lambda","domain":universe(0),"body":var(0)});
    value["declarations"]
        .as_array_mut()
        .unwrap()
        .insert(2, helper);
    value["declarations"][3]["constructors"][1]["fields"][1] = app(
        global("TypeAlias"),
        family["constructors"][1]["fields"][1].clone(),
    );
    check(&value, 0, "");
    value["declarations"][3]["constructors"][1]["fields"][2] = app(
        global("TypeAlias"),
        json!({"tag":"pi","domain":app(global("Chain"), var(1)), "body":global("Nat")}),
    );
    check(&value, 1, "only direct recursive fields");
}

#[test]
fn malformed_unknown_and_no_legacy_fallback() {
    for contents in [
        b"{\"format\":\"logos-proof-v2\",\"format\":\"logos-proof-v1\"}".as_slice(),
        b"{\"format\":\"logos-proof-v3\"}",
        b"{\"format\":\"logos-proof-v2\"}{}",
        b"\xff",
    ] {
        let out = run(contents, &["check", "--json", "-"]);
        assert_eq!(out.status.code(), Some(1), "{out:?}");
        assert!(out.stdout.is_empty());
    }
    let mut artifact = fixture("dependent-identity");
    artifact["capabilities"] = json!(["unsafe"]);
    check(&artifact, 1, "unknown field");
    artifact.as_object_mut().unwrap().remove("capabilities");
    artifact["declarations"][0]
        .as_object_mut()
        .unwrap()
        .remove("body");
    check(&artifact, 1, "missing field");
    artifact["declarations"][0]["body"] = json!({"tag":"program_ref","id":"forged"});
    check(&artifact, 1, "unknown variant");
    let mut artifact = fixture("dependent-identity");
    artifact["foundation"] = json!("logos-core-v1");
    check(&artifact, 1, "unsupported artifact");
}

#[test]
fn exhausts_bytes_and_depth_limits() {
    let mut artifact = fixture("dependent-identity");
    artifact["program_ref"] = json!(" ".repeat(1024 * 1024));
    check(&artifact, 1, "byte limit");
    let mut bytes = br#"{"format":"logos-proof-v2","declarations":"#.to_vec();
    bytes.extend(std::iter::repeat_n(b'[', 200));
    bytes.push(b'0');
    bytes.extend(std::iter::repeat_n(b']', 200));
    bytes.push(b'}');
    assert_eq!(
        run(&bytes, &["check", "--json", "-"]).status.code(),
        Some(1)
    );
}

// Declarations 0..=21 of the exponential neutral-DAG stress family: `combine`
// never reduces, so comparing its arguments can only spend the shared budget by
// unfolding the `d` definitions. Returns the family term `d18 zero`.
fn neutral_dag() -> (Value, Value) {
    let mut artifact = fixture("unreachable");
    let ds = artifact["declarations"].as_array_mut().unwrap();
    ds.truncate(1);
    let nat = global("Nat");
    let binary_ty = json!({"tag":"pi","domain":nat,"body":{"tag":"pi","domain":nat,"body":nat}});
    ds.push(json!({"kind":"postulate","id":"combine","type":binary_ty,"origin":"Stress input"}));
    ds.push(
        json!({"kind":"definition","id":"d0","type":{"tag":"pi","domain":nat,"body":nat},
        "body":{"tag":"lambda","domain":nat,"body":app(app(global("combine"), var(0)), var(0))}}),
    );
    for n in 1..19 {
        let prev = global(&format!("d{}", n - 1));
        ds.push(json!({"kind":"definition","id":format!("d{n}"),"type":{"tag":"pi","domain":nat,"body":nat},
            "body":{"tag":"lambda","domain":nat,"body":app(app(global("combine"), app(prev.clone(), var(0))), app(prev, var(0)))}}));
    }
    let a = app(global("d18"), global("zero"));
    ds.push(json!({"kind":"postulate","id":"P","type":{"tag":"pi","domain":nat,"body":universe(0)}, "origin":"Stress input"}));
    (artifact, a)
}

#[test]
fn conversion_congruence_accepts_the_previously_exhausted_identity() {
    // With stock conversion this artifact spends the 250,000 work budget
    // comparing `d18 zero` with itself, node by node down an exponential
    // unfolding. Both sides are the same typed term, so the bounded
    // congruence attempt settles each conversion in a few ticks.
    let (mut artifact, a) = neutral_dag();
    let ds = artifact["declarations"].as_array_mut().unwrap();
    ds.push(json!({"kind":"postulate","id":"witness","type":app(global("P"), a.clone()), "origin":"Stress input"}));
    ds.push(json!({"kind":"theorem","id":"result","type":app(global("P"), a.clone()),"body":global("witness")}));

    let normal = run(
        &serde_json::to_vec(&artifact).unwrap(),
        &["check", "--json", "-"],
    );
    assert_eq!(normal.status.code(), Some(0), "{normal:?}");
    let verified: Value = serde_json::from_slice(&normal.stdout).unwrap();
    assert_eq!(verified["status"], "verified");
    assert_eq!(verified["target"], "result");
    assert_eq!(verified["type"], app(global("P"), a.clone()));
    assert_eq!(
        verified["assumptions"]
            .as_array()
            .unwrap()
            .iter()
            .map(|item| item["id"].as_str().unwrap())
            .collect::<Vec<_>>(),
        ["P", "combine", "witness"]
    );

    // Strict mode still denies the postulates, with the identical judgment.
    let denied = check(&artifact, 3, "");
    assert_eq!(denied["status"], "policy_denied");
    assert_eq!(denied["target"], verified["target"]);
    assert_eq!(denied["type"], verified["type"]);
    assert_eq!(denied["assumptions"], verified["assumptions"]);
    assert_eq!(
        denied["unverified_program_ref"],
        verified["unverified_program_ref"]
    );
}

#[test]
fn conversion_of_dissimilar_shared_dags_is_settled_by_congruence() {
    // `d18 (identity zero)` and `d18 zero` are definitionally equal. They never
    // become syntactically identical, but every level has the same `d`
    // application with convertible arguments, so the bounded congruence attempt
    // settles the pair without unfolding the exponential tree.
    let (mut artifact, a) = neutral_dag();
    let ds = artifact["declarations"].as_array_mut().unwrap();
    let nat = global("Nat");
    ds.push(json!({"kind":"definition","id":"identity",
        "type":{"tag":"pi","domain":nat,"body":nat},
        "body":{"tag":"lambda","domain":nat,"body":var(0)}}));
    let hidden = app(global("d18"), app(global("identity"), global("zero")));
    ds.push(json!({"kind":"postulate","id":"witness","type":app(global("P"), hidden), "origin":"Stress input"}));
    ds.push(
        json!({"kind":"theorem","id":"result","type":app(global("P"), a.clone()),"body":global("witness")}),
    );
    let normal = run(
        &serde_json::to_vec(&artifact).unwrap(),
        &["check", "--json", "-"],
    );
    assert_eq!(normal.status.code(), Some(0), "{normal:?}");
    let verified: Value = serde_json::from_slice(&normal.stdout).unwrap();
    assert_eq!(verified["status"], "verified");
    assert_eq!(verified["target"], "result");
    assert_eq!(verified["type"], app(global("P"), a.clone()));

    // Strict mode still denies the postulates.
    let denied = check(&artifact, 3, "");
    assert_eq!(denied["status"], "policy_denied");
    assert_eq!(denied["type"], verified["type"]);
}

#[test]
fn conversion_congruence_keeps_ordinary_type_checking_first() {
    // A body that looks like the expected type but is not a term of it must
    // still be rejected: conversion compares the inferred type with the
    // expected type, never the term with the type.
    let mut artifact = fixture("unreachable");
    artifact["declarations"][2]["body"] = global("Nat");
    check(&artifact, 1, "type mismatch");

    let mut artifact = fixture("unreachable");
    let pi = json!({"tag":"pi","domain":global("Nat"),"body":global("Nat")});
    artifact["declarations"][2]["type"] = pi.clone();
    artifact["declarations"][2]["body"] = pi;
    check(&artifact, 1, "type mismatch");
}

#[test]
fn beta_and_iota_reduction_still_decide_conversion() {
    // Beta: `(lambda x : U0. U0) Nat` is syntactically different from `U0`
    // and only WHNF connects them; the body `Nat` has type `U0`.
    let mut artifact = fixture("unreachable");
    let beta_type = app(
        json!({"tag":"lambda","domain":universe(0),"body":universe(0)}),
        global("Nat"),
    );
    artifact["declarations"][2]["type"] = beta_type;
    artifact["declarations"][2]["body"] = global("Nat");
    check(&artifact, 0, "");

    // The same shape with a different reduct still fails.
    let mut artifact = fixture("unreachable");
    let beta_type = app(
        json!({"tag":"lambda","domain":universe(0),"body":universe(1)}),
        global("Nat"),
    );
    artifact["declarations"][2]["type"] = beta_type;
    artifact["declarations"][2]["body"] = global("Nat");
    check(&artifact, 1, "type mismatch");

    // Iota: the fixture's `partial (succ zero) (...)` type only reaches `Nat`
    // through the recursor, and the body `zero` has type `Nat`.
    let artifact = fixture("changing-index");
    let result = check(&artifact, 0, "");
    assert_eq!(result["target"], "reduces_to_nat");
    assert_eq!(result["assumptions"], json!([]));
}

#[test]
fn conversion_rejects_a_late_differing_subterm() {
    // `R a b` and `R a c` share every node but the last argument. The
    // reflexivity walk must reach that leaf and report a mismatch instead of
    // accepting the shared prefix.
    let mut artifact = fixture("unreachable");
    let ds = artifact["declarations"].as_array_mut().unwrap();
    let nat = global("Nat");
    let r_ty = json!({"tag":"pi","domain":nat,"body":{"tag":"pi","domain":nat,"body":universe(0)}});
    ds.insert(
        1,
        json!({"kind":"postulate","id":"R","type":r_ty, "origin":"Late mismatch input"}),
    );
    ds.push(json!({"kind":"postulate","id":"far","type":app(app(global("R"), global("zero")), app(global("succ"), global("zero"))), "origin":"Late mismatch input"}));
    ds.push(json!({"kind":"theorem","id":"clash","type":app(app(global("R"), global("zero")), global("zero")),"body":global("far")}));
    artifact["target"] = json!("clash");
    check(&artifact, 1, "type mismatch");
}
