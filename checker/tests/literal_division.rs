//! Literal integer division follows Python's floor, not truncated quotient.

use logos_checker::verify;
use serde_json::{Value, json};

fn int(value: &str) -> Value {
    json!({"tag": "int", "value": value})
}

fn div(left: Value, right: Value) -> Value {
    json!({"tag": "div", "left": left, "right": right})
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

fn refl(term: Value) -> Value {
    json!({"tag": "refl", "term": term})
}

fn accepts(dividend: &str, divisor: &str, quotient: &str) {
    let target = eq(div(int(dividend), int(divisor)), int(quotient));
    let checked = verify(&bundle(target, refl(int(quotient))))
        .unwrap_or_else(|error| panic!("{dividend} div {divisor}: {error}"));
    assert!(checked.judgment.custom_axioms.is_empty());
}

fn rejects(dividend: &str, divisor: &str, quotient: &str, diagnostic: &str) {
    let target = eq(div(int(dividend), int(divisor)), int(quotient));
    let error = verify(&bundle(target, refl(int(quotient))))
        .err()
        .unwrap_or_else(|| panic!("{dividend} div {divisor} = {quotient} accepted"));
    assert!(error.contains(diagnostic), "{error}");
}

#[test]
fn literal_division_floors_toward_negative_infinity() {
    accepts("-7", "2", "-4");
    accepts("7", "-2", "-4");
    accepts("-7", "-2", "3");
    accepts("7", "2", "3");
    accepts("-1", "2", "-1");
    accepts("1", "-2", "-1");
    accepts("-8", "2", "-4");
    accepts("8", "-2", "-4");
}

#[test]
fn truncated_quotients_are_rejected() {
    rejects("-7", "2", "-3", "proof conclusion mismatch");
    rejects("7", "-2", "-3", "proof conclusion mismatch");
    rejects("-1", "2", "0", "proof conclusion mismatch");
    rejects("1", "-2", "0", "proof conclusion mismatch");
}

#[test]
fn large_signed_literals_floor_exactly() {
    accepts(
        "-1000000000000000000000000000001",
        "2",
        "-500000000000000000000000000001",
    );
    rejects(
        "-1000000000000000000000000000001",
        "2",
        "-500000000000000000000000000000",
        "proof conclusion mismatch",
    );
}

#[test]
fn a_zero_divisor_is_refused() {
    rejects("1", "0", "0", "integer division by zero");
    rejects("-1", "0", "0", "integer division by zero");
}
