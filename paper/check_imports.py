#!/usr/bin/env python3
"""Which files can see the missing positivity axiom?

Parse headers only, including the unverified flow modules. Separately use
check_closure.py to check what the selected proof terms actually reference.
"""
import argparse
import json
import os
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from check_closure import CHECKED, roots
from check_november import prepare, require
from check_release import closure, import_graph
from receipt import sources

ASSUMPTION = "YM.SU5.FiniteGaugeData.LocalLimit.Positivity"


def run(root):
    prepare(root)
    project = root / "project"
    env = dict(os.environ, ELAN_HOME=str(root / "elan"),
               PATH=f"{root / 'elan/bin'}:{os.environ['PATH']}")
    modules, edges = import_graph(project, (p for p in sources(project) if p.endswith(".lean")), env)
    marker = modules[ASSUMPTION]
    require("axiom exactTop_missing : ExactTop" in (project / marker).read_text(),
            "the status of ExactTop has changed, review the assumption")
    print(f"Parsed {len(modules)} project headers")
    claims = json.loads((HERE / "claims.json").read_text())
    for s in claims["steps"]:
        if not s["lean"]:
            continue
        m = s["lean"]["module"]
        files = closure(edges, modules[m])
        status = "selected" if s["id"] in CHECKED else "outside receipt"
        state = "reachable" if marker in files else "absent"
        print(f"{m} ({status}) {len(files)} modules, positivity assumption {state}")
    files = set()
    for m in {m for m, _ in roots()}:
        files.update(closure(edges, modules[m]))
    require(marker not in files, "selected roots now import the positivity assumption")
    print(f"PASS missing positivity axiom file absent from {len(files)} selected project imports")
    print("An import is not a proof dependency. Check the actual terms with check_closure.py.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    run(parser.parse_args().directory.resolve())
