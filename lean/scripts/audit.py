#!/usr/bin/env python3
# Copyright (C) Dave Goel 2026--now. See LICENSE.
"""Verify source hygiene, claim-map alignment, and Lean kernel axiom reports."""
import argparse
import csv
import json
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
REPORT = re.compile(
    r"^'([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",
    re.M,
)
FORBIDDEN = re.compile(
    r"\b(?:sorry|sorryAx|admit|axiom|native_decide|unsafe|extern|implemented_by|"
    r"csimp|debug\.skipKernelTC|Lean\.ofReduceBool|Lean\.trustCompiler)\b|"
    r"\bdecide\s+\+native\b"
)


def check(condition, message):
    if not condition:
        raise ValueError(message)


def strip_comments(text):
    """Remove Lean line and block comments so prose words like 'axiom' do not false-trigger."""
    out = []
    i, n = 0, len(text)
    depth = 0
    while i < n:
        if depth == 0 and text[i : i + 2] == "--":
            j = text.find("\n", i)
            i = n if j == -1 else j
        elif text[i : i + 2] == "/-":
            depth += 1
            i += 2
        elif depth > 0 and text[i : i + 2] == "-/":
            depth -= 1
            i += 2
        elif depth == 0:
            out.append(text[i])
            i += 1
        else:
            i += 1
    return "".join(out)


def read_map():
    with (ROOT / "CLAIM_MAP.tsv").open(encoding="utf-8") as stream:
        rows = list(csv.DictReader(stream, delimiter="\t"))
    mapped = {}
    compared = set()
    for number, row in enumerate(rows, 2):
        check(None not in row and None not in row.values(), f"Malformed row {number}")
        name = row["lean_declaration"].strip()
        if name:
            check(
                re.fullmatch(r"BertschFermiGas\.[\w'.]+", name),
                f"Invalid declaration name at row {number}: {name}",
            )
            mapped.setdefault(name, []).append(str(number))
        if row["comparator"].strip() == "yes":
            check(bool(name), f"Compared row {number} missing declaration name")
            compared.add(name)
    config = json.loads((ROOT / "comparator.json").read_text(encoding="utf-8"))
    check(
        set(config["theorem_names"]) == compared,
        f"comparator.json differs from CLAIM_MAP.tsv: {set(config['theorem_names']) ^ compared}",
    )
    check(set(config["permitted_axioms"]) == ALLOWED, "Unexpected permitted_axioms")
    return mapped, compared


def scan(names, compared):
    for source in sorted(ROOT.rglob("*.lean")):
        if any(part in {".git", ".lake"} for part in source.parts):
            continue
        raw = source.read_text(encoding="utf-8")
        code = strip_comments(raw)
        if source == ROOT / "RegistryChallenge.lean":
            code, count = re.subn(r":=\s*by\s+sorry\b", ":= by", code)
            check(
                count == len(compared),
                f"RegistryChallenge.lean has {count} sorry placeholders, expected {len(compared)}",
            )
        if source == ROOT / "PrintAxioms.lean":
            code = re.sub(r"^#print\s+axioms\s+\S+", "", code, flags=re.M)
        hit = FORBIDDEN.search(code)
        check(not hit, f"Forbidden construct in {source.relative_to(ROOT)}: {hit.group(0) if hit else ''}")
    probes = re.findall(
        r"^#print axioms (\S+)$",
        (ROOT / "PrintAxioms.lean").read_text(encoding="utf-8"),
        re.M,
    )
    check(
        set(probes) == set(names) and len(probes) == len(names),
        f"PrintAxioms.lean and CLAIM_MAP.tsv disagree: {set(probes) ^ set(names)}",
    )


def parse(output, names):
    result = {}
    for name, raw in REPORT.findall(output):
        used = {term.strip() for term in raw.split(",") if term.strip()}
        check(used <= ALLOWED, f"{name} uses unexpected axioms: {sorted(used - ALLOWED)}")
        check(name not in result, f"Duplicate axiom report for {name}")
        result[name] = ", ".join(sorted(used)) or "none"
    check(set(result) == set(names), f"Axiom report mismatch: {set(result) ^ set(names)}")
    return result


def verify_axioms(names):
    output = subprocess.check_output(
        ["lake", "env", "lean", "PrintAxioms.lean"], cwd=ROOT, text=True
    )
    axioms = parse(output, names)
    for name in sorted(axioms):
        print(f"OK {name}: [{axioms[name]}]")


def test():
    sample = "BertschFermiGas.probe"
    assert parse(f"'{sample}' depends on axioms: [Quot.sound]", [sample])[sample] == "Quot.sound"
    assert parse(f"'{sample}' does not depend on any axioms", [sample])[sample] == "none"
    for bad in ["", f"'{sample}' depends on axioms: [sorryAx]"]:
        try:
            parse(bad, [sample])
        except ValueError:
            continue
        raise AssertionError("Invalid axiom output accepted")
    assert "axiom" not in strip_comments("-- no axiom here\n/- axiom -/\ndef x := 1")
    print("PASS parser tests")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--scan", action="store_true")
    modes.add_argument("--test", action="store_true")
    args = parser.parse_args()
    if args.test:
        test()
        return
    names, compared = read_map()
    scan(names, compared)
    if args.scan:
        print(f"PASS source and declaration lists ({len(names)} mapped, {len(compared)} compared)")
        return
    verify_axioms(names)
    print("PASS Build, source checks and mapped axiom reports.")


if __name__ == "__main__":
    main()
