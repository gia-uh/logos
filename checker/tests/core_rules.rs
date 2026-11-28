use logos_checker::verify;
use serde_json::{Value, json};

fn bound(index: usize) -> Value {
    json!({"tag": "bound", "index": index})
}

fn eq(left: Value, right: Value) -> Value {
    json!({"tag": "eq", "left": left, "right": right})
}

fn bundle(target: Value, proof: Value) -> Vec<u8> {
    serde_json::to_vec(&json!({
        "format": "logos-proof-v1",
        "theory": "logos-core-v1",
        "name": null,
        "declarations": [],
        "custom_axioms": [],
        "lemmas": [],
        "target": target,
        "proof": proof,
    }))
    .unwrap()
}

/// forall a, forall c, (exists x, x = a) -> a = a
fn existential_elimination() -> (Value, Value) {
    let existential = json!({
        "tag": "exists", "name": "x", "sort": "int",
        "body": eq(bound(0), bound(2))
    });
    let target = json!({
        "tag": "forall", "name": "a", "sort": "int", "body":
        {"tag": "forall", "name": "c", "sort": "int", "body":
        {"tag": "implies", "left": existential.clone(), "right": eq(bound(1), bound(1))}}
    });
    let proof = json!({
        "tag": "forall_intro", "name": "a", "sort": "int", "body":
        {"tag": "forall_intro", "name": "c", "sort": "int", "body":
        {"tag": "implies_intro", "binder": "e", "premise": existential, "body":
        {"tag": "exists_elim", "proof": {"tag": "hyp_ref", "binder": "e"},
            "name": "x", "binder": "h",
            "body": {"tag": "refl", "term": bound(2)}}}}
    });
    (target, proof)
}

#[test]
fn eliminates_an_existential_with_a_fresh_witness() {
    let (target, proof) = existential_elimination();
    let checked = verify(&bundle(target, proof)).unwrap_or_else(|error| panic!("{error}"));
    assert!(checked.judgment.custom_axioms.is_empty());
    let step = checked
        .steps
        .iter()
        .find(|step| step.rule == "exists_elim")
        .expect("checked existential elimination step");
    assert_eq!(step.binder.as_deref(), Some("x"));
    assert!(step.discharged.is_some());
}

#[test]
fn rejects_an_escaping_eigenvariable() {
    let (target, mut proof) = existential_elimination();
    proof["body"]["body"]["body"]["body"]["term"] = bound(0);
    let error = verify(&bundle(target, proof)).err().unwrap();
    assert!(error.contains("eigenvariable escapes"), "{error}");
}

#[test]
fn rejects_eliminating_a_non_existential() {
    let (target, mut proof) = existential_elimination();
    proof["body"]["body"]["body"]["proof"] = json!({"tag": "refl", "term": bound(1)});
    let error = verify(&bundle(target, proof)).err().unwrap();
    assert!(error.contains("requires an existential"), "{error}");
}

/// forall a, forall b, a = b -> b = b
fn equality_substitution() -> (Value, Value) {
    let target = json!({
        "tag": "forall", "name": "a", "sort": "int", "body":
        {"tag": "forall", "name": "b", "sort": "int", "body":
        {"tag": "implies", "left": eq(bound(1), bound(0)), "right": eq(bound(0), bound(0))}}
    });
    let proof = json!({
        "tag": "forall_intro", "name": "a", "sort": "int", "body":
        {"tag": "forall_intro", "name": "b", "sort": "int", "body":
        {"tag": "implies_intro", "binder": "h", "premise": eq(bound(1), bound(0)), "body":
        {"tag": "eq_subst", "equality": {"tag": "hyp_ref", "binder": "h"},
            "context": eq(bound(0), bound(0)),
            "proof": {"tag": "refl", "term": bound(1)}}}}
    });
    (target, proof)
}

#[test]
fn substitutes_an_equality_inside_a_proposition() {
    let (target, proof) = equality_substitution();
    let checked = verify(&bundle(target, proof)).unwrap_or_else(|error| panic!("{error}"));
    assert!(checked.judgment.custom_axioms.is_empty());
    assert!(checked.steps.iter().any(|step| step.rule == "eq_subst"));
}

#[test]
fn rejects_a_premise_that_does_not_match_the_left_instance() {
    let (target, mut proof) = equality_substitution();
    proof["body"]["body"]["body"]["proof"]["term"] = bound(0);
    let error = verify(&bundle(target, proof)).err().unwrap();
    assert!(error.contains("does not establish P(left)"), "{error}");
}

#[test]
fn rejects_a_non_proposition_template() {
    let (target, mut proof) = equality_substitution();
    proof["body"]["body"]["body"]["context"] = json!({"tag": "int", "value": "0"});
    let error = verify(&bundle(target, proof)).err().unwrap();
    assert!(error.contains("has sort int, expected prop"), "{error}");
}

fn len(seq: Value) -> Value {
    json!({"tag": "len", "seq": seq})
}

/// forall x : int, (exists x : seq, len(x) = outer x) -> forall x : int, 0 <= outer x
fn sequence_elimination() -> (Value, Value) {
    let zero = json!({"tag": "int", "value": "0"});
    let nonnegative = |term: Value| json!({"tag": "le", "left": zero, "right": term});
    let existential = json!({"tag": "exists", "name": "x", "sort": "seq",
                             "body": eq(len(bound(0)), bound(1))});
    let target = json!({"tag": "forall", "name": "x", "sort": "int", "body":
        {"tag": "implies", "left": existential, "right":
        {"tag": "forall", "name": "x", "sort": "int", "body": nonnegative(bound(1))}}
    });
    let proof = json!({"tag": "forall_intro", "name": "x", "sort": "int", "body":
        {"tag": "implies_intro", "binder": "given", "premise": existential, "body":
        {"tag": "exists_elim", "proof": {"tag": "hyp_ref", "binder": "given"},
         "name": "x", "binder": "size", "body":
        {"tag": "forall_intro", "name": "x", "sort": "int", "body":
        {"tag": "eq_subst", "equality": {"tag": "hyp_ref", "binder": "size"},
         "context": nonnegative(bound(0)),
         "proof": {"tag": "core_law", "id": "length_nonneg", "args": [bound(1)]}}}}}
    });
    (target, proof)
}

#[test]
fn eliminates_sequence_existential_under_a_shadowing_binder() {
    let (target, proof) = sequence_elimination();
    let checked = verify(&bundle(target, proof)).unwrap_or_else(|error| panic!("{error}"));
    assert!(checked.judgment.custom_axioms.is_empty());
}

#[test]
fn rejects_sequence_eigenvariable_escape() {
    let (target, mut proof) = sequence_elimination();
    proof["body"]["body"]["body"] = json!({"tag": "refl", "term": bound(0)});
    let error = verify(&bundle(target, proof)).err().unwrap();
    assert!(error.contains("eigenvariable escapes"), "{error}");
}

#[test]
fn rejects_sequence_eigenvariable_escape_below_binder_inside_length() {
    let (target, mut proof) = sequence_elimination();
    proof["body"]["body"]["body"]["body"] = json!({"tag": "refl", "term": len(bound(1))});
    let error = verify(&bundle(target, proof)).err().unwrap();
    assert!(error.contains("eigenvariable escapes"), "{error}");
}

#[test]
fn rejects_an_outer_integer_used_as_the_sequence_witness() {
    let (target, mut proof) = sequence_elimination();
    proof["body"]["body"]["body"]["body"]["proof"]["args"] = json!([bound(2)]);
    let error = verify(&bundle(target, proof)).err().unwrap();
    assert!(error.contains("expected seq"), "{error}");
}
