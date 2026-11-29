// Regression coverage for the bounded congruence pre-pass in `Kernel::convert`.
//
// The family is the one reported in review: `d{n} x` duplicates its argument
// once per level, so a stock conversion compares two exponential unfoldings.
// The witness and target differ only in an `identity zero` versus `zero`
// argument, which congruence settles without unfolding the definitions.

use serde_json::{Value, json};
use std::{
    collections::HashMap,
    io::Write,
    path::Path,
    process::{Command, Stdio},
};

fn global(id: &str) -> Value {
    json!({"tag": "global", "id": id})
}

fn var(index: u32) -> Value {
    json!({"tag": "var", "index": index})
}

fn universe(level: u32) -> Value {
    json!({"tag": "universe", "level": level})
}

fn app(function: Value, argument: Value) -> Value {
    json!({"tag": "app", "function": function, "argument": argument})
}

fn lam(domain: Value, body: Value) -> Value {
    json!({"tag": "lambda", "domain": domain, "body": body})
}

fn pi(domain: Value, body: Value) -> Value {
    json!({"tag": "pi", "domain": domain, "body": body})
}

fn fixture(name: &str) -> Value {
    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/foundation")
        .join(format!("{name}.json"));
    serde_json::from_slice(&std::fs::read(path).unwrap()).unwrap()
}

fn run(value: &Value, strict: bool) -> (i32, Value) {
    let mut command = Command::new(env!("CARGO_BIN_EXE_logos"));
    command.current_dir(std::env::temp_dir()).arg("check");
    if strict {
        command.arg("--strict");
    }
    let mut child = command
        .args(["--json", "-"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    child
        .stdin
        .take()
        .unwrap()
        .write_all(&serde_json::to_vec(value).unwrap())
        .unwrap();
    let output = child.wait_with_output().unwrap();
    let stream = if output.stdout.is_empty() {
        &output.stderr
    } else {
        &output.stdout
    };
    (
        output.status.code().unwrap(),
        serde_json::from_slice(stream).unwrap(),
    )
}

fn nat_inductive() -> Value {
    json!({
        "kind": "inductive",
        "id": "Nat",
        "parameters": [],
        "indices": [],
        "sort": 0,
        "constructors": [
            {"id": "zero", "fields": [], "indices": []},
            {"id": "succ", "fields": [global("Nat")], "indices": []}
        ],
        "eliminators": []
    })
}

// `combine`/`d0..dN` exactly as in the review artifact, then a `P` postulate,
// a `witness` whose type hides `identity zero`, and `result` at `dN zero`.
fn dissim(n: usize) -> Value {
    let nat = global("Nat");
    let mut declarations = vec![
        nat_inductive(),
        json!({
            "kind": "postulate",
            "id": "combine",
            "type": pi(nat.clone(), pi(nat.clone(), nat.clone())),
            "origin": "stress"
        }),
        json!({
            "kind": "definition",
            "id": "d0",
            "type": pi(nat.clone(), nat.clone()),
            "body": lam(nat.clone(), app(app(global("combine"), var(0)), var(0)))
        }),
    ];
    for level in 1..=n {
        let previous = global(&format!("d{}", level - 1));
        declarations.push(json!({
            "kind": "definition",
            "id": format!("d{level}"),
            "type": pi(nat.clone(), nat.clone()),
            "body": lam(nat.clone(), app(
                app(global("combine"), app(previous.clone(), var(0))),
                app(previous, var(0))
            ))
        }));
    }
    declarations.push(json!({
        "kind": "definition",
        "id": "identity",
        "type": pi(nat.clone(), nat.clone()),
        "body": lam(nat.clone(), var(0))
    }));
    declarations.push(json!({
        "kind": "postulate",
        "id": "P",
        "type": pi(nat.clone(), universe(0)),
        "origin": "stress"
    }));
    let hidden = app(
        global(&format!("d{n}")),
        app(global("identity"), global("zero")),
    );
    declarations.push(json!({
        "kind": "postulate",
        "id": "witness",
        "type": app(global("P"), hidden),
        "origin": "stress"
    }));
    declarations.push(json!({
        "kind": "theorem",
        "id": "result",
        "type": app(global("P"), app(global(&format!("d{n}")), global("zero"))),
        "body": global("witness")
    }));
    json!({
        "format": "logos-proof-v2",
        "foundation": "logos-foundation-v1",
        "declarations": declarations,
        "target": "result"
    })
}

#[test]
fn the_reported_neighbor_family_is_verified_with_the_same_judgment() {
    for n in 11..=13 {
        let artifact = dissim(n);
        let expected_type = app(global("P"), app(global(&format!("d{n}")), global("zero")));

        let (code, judgment) = run(&artifact, false);
        assert_eq!(code, 0, "d{n} normal: {judgment}");
        assert_eq!(judgment["status"], "verified");
        assert_eq!(judgment["target"], "result");
        assert_eq!(judgment["type"], expected_type, "d{n} normal type");

        let (code, judgment) = run(&artifact, true);
        assert_eq!(code, 3, "d{n} strict: {judgment}");
        assert_eq!(judgment["status"], "policy_denied");
        assert_eq!(judgment["target"], "result");
        assert_eq!(judgment["type"], expected_type, "d{n} strict type");
        // `combine`, `P`, and `witness` are the declared assumptions.
        assert_eq!(judgment["assumptions"].as_array().unwrap().len(), 3);
    }
}

#[test]
fn the_clean_variant_has_no_assumptions_in_either_mode() {
    // Replace the postulates with theorems and state the result as an
    // implication carrying its own witness, as the strict-clean review variant
    // does. Nothing is assumed, so `--strict` verifies too.
    let mut artifact = dissim(12);
    let nat = global("Nat");
    for declaration in artifact["declarations"].as_array_mut().unwrap() {
        match declaration["id"].as_str().unwrap() {
            "combine" => {
                declaration["kind"] = json!("theorem");
                declaration["body"] = lam(nat.clone(), lam(nat.clone(), var(1)));
                declaration.as_object_mut().unwrap().remove("origin");
            }
            "P" => {
                declaration["kind"] = json!("theorem");
                declaration["body"] = lam(nat.clone(), nat.clone());
                declaration.as_object_mut().unwrap().remove("origin");
            }
            _ => {}
        }
    }
    let hidden = app(
        global("P"),
        app(global("d12"), app(global("identity"), global("zero"))),
    );
    let visible = app(global("P"), app(global("d12"), global("zero")));
    let declarations = artifact["declarations"].as_array_mut().unwrap();
    declarations
        .retain(|declaration| !matches!(declaration["id"].as_str(), Some("witness" | "result")));
    declarations.push(json!({
        "kind": "theorem",
        "id": "result",
        "type": pi(hidden.clone(), visible),
        "body": lam(hidden, var(0))
    }));
    for strict in [false, true] {
        let (code, judgment) = run(&artifact, strict);
        assert_eq!(code, 0, "strict={strict}: {judgment}");
        assert_eq!(judgment["status"], "verified");
        assert_eq!(judgment["assumptions"], json!([]));
    }
}

#[test]
fn a_zero_postulate_indexed_variant_is_verified_strictly() {
    // Independently reported strict-clean regression: same exponential family,
    // but an indexed `P` inductive and no postulates at all. The stock checker
    // verifies it; the old probe exhausted the budget at declaration 16.
    let artifact = fixture("closed-index-d12");
    for strict in [false, true] {
        let (code, judgment) = run(&artifact, strict);
        assert_eq!(code, 0, "strict={strict}: {judgment}");
        assert_eq!(judgment["status"], "verified");
        assert_eq!(judgment["target"], "result");
        assert_eq!(judgment["assumptions"], json!([]));
    }
}

#[test]
fn an_unused_index_argument_is_verified_like_stock() {
    // The target type applies `K : Nat -> U0`, which erases its argument. The
    // witness applies the same `K` to an exponential `h16 zero`. The stock
    // checker reduces the outer `K` and never unfolds the argument; the
    // speculative attempt must reach its fuel cap and fall through instead of
    // spending the global budget on the argument.
    let artifact = fixture("unused-index-16");
    for strict in [false, true] {
        let (code, judgment) = run(&artifact, strict);
        assert_eq!(code, 0, "strict={strict}: {judgment}");
        assert_eq!(judgment["status"], "verified");
        assert_eq!(judgment["target"], "result");
        assert_eq!(judgment["assumptions"], json!([]));
    }
}

#[test]
fn an_ill_typed_unused_index_variant_is_rejected() {
    let mut artifact = fixture("unused-index-16");
    artifact["declarations"]
        .as_array_mut()
        .unwrap()
        .last_mut()
        .unwrap()["type"] = pi(global("Nat"), global("Nat"));
    let (code, judgment) = run(&artifact, false);
    assert_eq!(code, 1, "{judgment}");
    assert!(
        judgment["error"]
            .as_str()
            .unwrap()
            .contains("type mismatch"),
        "{judgment}"
    );
}

#[test]
fn a_beta_equal_witness_is_verified() {
    let mut artifact = dissim(12);
    let nat = global("Nat");
    let identity_redex = app(lam(nat.clone(), var(0)), global("zero"));
    let hidden = app(global("d12"), identity_redex);
    for declaration in artifact["declarations"].as_array_mut().unwrap() {
        if declaration["id"] == "witness" {
            declaration["type"] = app(global("P"), hidden.clone());
        }
    }
    let (code, judgment) = run(&artifact, false);
    assert_eq!(code, 0, "{judgment}");
    assert_eq!(judgment["status"], "verified");
    assert_eq!(judgment["target"], "result");
}

#[test]
fn a_changed_target_type_is_rejected() {
    let mut artifact = dissim(12);
    artifact["declarations"]
        .as_array_mut()
        .unwrap()
        .last_mut()
        .unwrap()["type"] = global("Nat");
    let (code, judgment) = run(&artifact, false);
    assert_eq!(code, 1, "{judgment}");
    assert_eq!(judgment["status"], "error");
    assert!(
        judgment["error"]
            .as_str()
            .unwrap()
            .contains("type mismatch"),
        "{judgment}"
    );
}

#[test]
fn a_substituted_global_in_the_witness_is_rejected() {
    let mut artifact = dissim(12);
    for declaration in artifact["declarations"].as_array_mut().unwrap() {
        if declaration["id"] == "witness" {
            let text = declaration["type"]
                .to_string()
                .replace("\"identity\"", "\"ghost_identity\"");
            declaration["type"] = serde_json::from_str(&text).unwrap();
        }
    }
    let (code, judgment) = run(&artifact, false);
    assert_eq!(code, 1, "{judgment}");
    assert!(
        judgment["error"]
            .as_str()
            .unwrap()
            .contains("unknown or forward global"),
        "{judgment}"
    );
}

// A different family in which the two sides never share a top-level global:
// `a{n} x` and `b{n} x` are separately defined copies of the same exponential
// unfolding. Congruence cannot collapse them, so depth 14 still exhausts the
// 250,000-tick budget in both the stock checker and this one.
fn distinct(n: usize) -> Value {
    let nat = global("Nat");
    let mut declarations = vec![
        nat_inductive(),
        json!({
            "kind": "postulate",
            "id": "combine",
            "type": pi(nat.clone(), pi(nat.clone(), nat.clone())),
            "origin": "stress"
        }),
    ];
    for name in ["a", "b"] {
        declarations.push(json!({
            "kind": "definition",
            "id": format!("{name}0"),
            "type": pi(nat.clone(), nat.clone()),
            "body": lam(nat.clone(), var(0))
        }));
    }
    for level in 1..=n {
        for name in ["a", "b"] {
            let previous = global(&format!("{name}{}", level - 1));
            declarations.push(json!({
                "kind": "definition",
                "id": format!("{name}{level}"),
                "type": pi(nat.clone(), nat.clone()),
                "body": lam(nat.clone(), app(
                    app(global("combine"), app(previous.clone(), var(0))),
                    app(previous, var(0))
                ))
            }));
        }
    }
    declarations.push(json!({
        "kind": "definition",
        "id": "identity",
        "type": pi(nat.clone(), nat.clone()),
        "body": lam(nat.clone(), var(0))
    }));
    declarations.push(json!({
        "kind": "postulate",
        "id": "P",
        "type": pi(nat.clone(), universe(0)),
        "origin": "stress"
    }));
    declarations.push(json!({
        "kind": "postulate",
        "id": "witness",
        "type": app(global("P"), app(global(&format!("a{n}")), app(global("identity"), global("zero")))),
        "origin": "stress"
    }));
    declarations.push(json!({
        "kind": "theorem",
        "id": "result",
        "type": app(global("P"), app(global(&format!("b{n}")), global("zero"))),
        "body": global("witness")
    }));
    json!({
        "format": "logos-proof-v2",
        "foundation": "logos-foundation-v1",
        "declarations": declarations,
        "target": "result"
    })
}

#[test]
fn a_genuinely_exhausting_family_is_still_rejected() {
    let (code, judgment) = run(&distinct(14), false);
    assert_eq!(code, 1, "{judgment}");
    assert!(
        judgment["error"]
            .as_str()
            .unwrap()
            .contains("work limit exceeded"),
        "{judgment}"
    );
}

// A near-bound artifact that the stock checker accepts. It repeats the graph
// proof five times under fresh names, reaching 224,425 stock ticks; the
// height-bounded attempt must keep it under 250,000 instead of paying its
// speculative cost on the deeper inductive types.
fn renamed(value: &mut Value, mapping: &HashMap<String, String>) {
    match value {
        Value::Object(object) => {
            if object.get("tag").and_then(Value::as_str) == Some("global") {
                let id = object.get("id").and_then(Value::as_str).map(str::to_owned);
                if let Some(id) = id {
                    if let Some(new) = mapping.get(&id) {
                        object.insert("id".into(), json!(new));
                    }
                }
            }
            for child in object.values_mut() {
                renamed(child, mapping);
            }
        }
        Value::Array(items) => {
            for child in items {
                renamed(child, mapping);
            }
        }
        _ => {}
    }
}

fn graph_copies(copies: usize) -> Value {
    let source: Value = serde_json::from_slice(
        &std::fs::read(
            Path::new(env!("CARGO_MANIFEST_DIR"))
                .join("tests/fixtures/foundation/graph-reachable.json"),
        )
        .unwrap(),
    )
    .unwrap();
    let original = source["declarations"].as_array().unwrap();
    let mut declarations = Vec::new();
    for copy in 0..copies {
        let mut mapping = HashMap::new();
        for declaration in original {
            mapping.insert(
                declaration["id"].as_str().unwrap().to_owned(),
                format!("{}.c{copy}", declaration["id"].as_str().unwrap()),
            );
            for key in ["constructors", "eliminators"] {
                if let Some(Value::Array(items)) = declaration.get(key) {
                    for item in items {
                        mapping.insert(
                            item["id"].as_str().unwrap().to_owned(),
                            format!("{}.c{copy}", item["id"].as_str().unwrap()),
                        );
                    }
                }
            }
        }
        for declaration in original {
            let mut declaration = declaration.clone();
            renamed(&mut declaration, &mapping);
            declaration["id"] = json!(mapping[declaration["id"].as_str().unwrap()]);
            for key in ["constructors", "eliminators"] {
                if let Some(Value::Array(items)) = declaration.get_mut(key) {
                    for item in items {
                        item["id"] = json!(mapping[item["id"].as_str().unwrap()]);
                    }
                }
            }
            declarations.push(declaration);
        }
    }
    let target = format!("{}.c{}", source["target"].as_str().unwrap(), copies - 1);
    json!({
        "format": source["format"],
        "foundation": source["foundation"],
        "declarations": declarations,
        "target": target
    })
}

#[test]
fn a_near_bound_graph_family_is_still_verified() {
    let artifact = graph_copies(5);
    let (code, judgment) = run(&artifact, false);
    assert_eq!(code, 0, "{}", judgment["error"]);
    assert_eq!(judgment["status"], "verified");
    assert_eq!(judgment["target"], "finite_graph.c4");
    assert_eq!(judgment["assumptions"], json!([]));
}
