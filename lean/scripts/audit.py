#!/usr/bin/env python3
# Copyright (C) Dave Goel 2026--now. See LICENSE.
"""Scan Spatial sources and check the axiom reports from PrintAxioms.lean."""
import argparse
from collections import Counter
import json
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
CHALLENGE = Path("Challenge.lean")
PROBE = Path("PrintAxioms.lean")
BANNED = re.compile(r"\b(?:sorry|sorryAx|admit|native_decide|implemented_by|extern|unsafe|"
                    r"debug\.skipKernelTC|csimp|axiom|axioms)\b")
OPEN_PROOF = re.compile(r":=\s*(?:by\s+)?(sorry)[ \t]*(?:--[^\n]*)?$", re.M)
CHECK = re.compile(r"^[ \t]*#check[ \t]+@(\S+)[ \t]*$", re.M)
PRINT = re.compile(r"^[ \t]*#print[ \t]+(axioms)[ \t]+(\S+)[ \t]*$", re.M)
ROW = re.compile(r"^'(\S+)' (?:depends on axioms:\s*\[([^\]]*)\]|"
                 r"does not depend on any axioms)[ \t]*$", re.M)


def fail(error):
    raise error


def scan():
    config = json.loads(Path("comparator.json").read_bytes())
    if not isinstance(config, dict):
        raise SystemExit("Expected a JSON object in comparator.json")
    if (config.get("challenge_module"), config.get("solution_module")) != ("Challenge", "Solution"):
        raise SystemExit("Expected Challenge and Solution in comparator.json")
    if "enable_nanoda" in config or "external_kernels" in config:
        raise SystemExit("Keep extra kernel settings out of comparator.json")
    for key in ("theorem_names", "definition_names", "permitted_axioms"):
        values = config.get(key)
        if (not isinstance(values, list)
                or not all(isinstance(v, str) and v.strip() for v in values)
                or len(set(values)) != len(values)):
            raise SystemExit(f"Expected a list of distinct names in {key}")
    if sorted(config["permitted_axioms"]) != sorted(ALLOWED):
        raise SystemExit("Unexpected axiom permissions in comparator.json")
    targets = config["theorem_names"]
    if not targets:
        raise SystemExit("Expected at least one comparison target")
    for path in (Path("Spatial.lean"), Path("Solution.lean"), CHALLENGE, PROBE):
        if not path.is_file():
            raise SystemExit(f"Missing {path}")

    # Inspect comments too. Only open challenge bodies and the probe command
    # receive exceptions. The comparison checks the actual statement names.
    for directory, folders, files in os.walk(".", onerror=fail):
        folders[:] = sorted(d for d in folders if d not in {".git", ".lake"})
        for file in sorted(files):
            if not file.endswith(".lean"):
                continue
            path = Path(directory, file)
            source = path.read_text(encoding="utf-8")
            exceptions = set()
            if path == CHALLENGE:
                if Path("formalization.yaml").is_file():
                    lines, size = len(source.splitlines()), path.stat().st_size
                    if lines > 1000 or size > 102400:
                        raise SystemExit(f"{path}: {lines} lines, {size} bytes exceeds the submission limit")
                exceptions = {m.start(1) for m in OPEN_PROOF.finditer(source)}
                if len(exceptions) != len(targets):
                    raise SystemExit(f"{path}: expected {len(targets)} open proofs, found {len(exceptions)}")
            elif path == PROBE:
                exceptions = {m.start(1) for m in PRINT.finditer(source)}
            for hit in BANNED.finditer(source):
                if hit.start() not in exceptions:
                    line = source.count("\n", 0, hit.start()) + 1
                    raise SystemExit(f"{path}:{line}: prohibited word {hit.group()}")

    probe = PROBE.read_text(encoding="utf-8")
    names = [m.group(2) for m in PRINT.finditer(probe)]
    if len(set(names)) != len(names) or Counter(CHECK.findall(probe)) != Counter(names):
        raise SystemExit(f"{PROBE}: expected one #check @ and one #print axioms per declaration")
    missing = set(targets) - set(names)
    if missing:
        raise SystemExit(f"{PROBE}: missing comparison targets {sorted(missing)}")
    return names


def report(output, names):
    found = {}
    for name, raw in ROW.findall(output):
        if name not in names or name in found:
            raise SystemExit(f"Unexpected or duplicate axiom list for {name}")
        axioms = {a.strip() for a in raw.split(",") if a.strip()}
        if axioms - ALLOWED:
            raise SystemExit(f"{name}: unexpected axioms {sorted(axioms - ALLOWED)}")
        found[name] = ", ".join(f"`{a}`" for a in sorted(axioms)) or "None"
    missing = set(names) - found.keys()
    if missing:
        raise SystemExit(f"Missing axiom reports for {sorted(missing)}")
    rows = ["# Kernel axioms", "",
            "See the theorem types for hypotheses and the claim map for their interpretation.",
            "", "| Declaration | Kernel axioms |", "| --- | --- |"]
    rows.extend(f"| `{name}` | {found[name]} |" for name in names)
    return "\n".join(rows) + "\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--scan", action="store_true", help="check the sources without running Lean")
    modes.add_argument("--markdown", action="store_true", help="print the checked table to stdout")
    args = parser.parse_args()
    os.chdir(ROOT)
    names = scan()
    if args.scan:
        return
    result = subprocess.run(["lake", "env", "lean", str(PROBE)],
                            stdout=subprocess.PIPE, encoding="utf-8")
    if result.returncode:
        print(result.stdout, end="", file=sys.stderr)
        raise SystemExit(result.returncode)
    if not args.markdown:
        print(result.stdout, end="")
    table = report(result.stdout, names)
    if args.markdown:
        print(table, end="")
    elif Path("AUDIT.md").exists() and Path("AUDIT.md").read_bytes() != table.encode():
        raise SystemExit("AUDIT.md differs from the current kernel axiom report")


if __name__ == "__main__":
    main()
