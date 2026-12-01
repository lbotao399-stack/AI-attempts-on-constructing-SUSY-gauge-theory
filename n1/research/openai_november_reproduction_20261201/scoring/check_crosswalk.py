#!/usr/bin/env python3
"""Replay rubric migration against the exact pinned v1 ledger."""
import json, sys
from collections import Counter
from pathlib import Path

def check(ledger, rubric):
    assert ledger["map_version"] == rubric["baseline_ledger_version"]
    milestones = {m["id"]: m for m in ledger["milestones"]}
    routes = sorted(r["id"] for r in ledger["routes"])
    stages = rubric["stages"]
    assert len(stages) == 6
    assert Counter(x for s in stages for x in s["ids"]) == Counter(milestones.keys())
    assert sum(s["weight"] for s in stages) == ledger["scoring"]["total"] == 100
    seen = set()
    scores = dict.fromkeys(routes, 0)
    for s in stages:
        assert s["id"] not in seen
        assert set(s["prerequisites"]) <= seen
        seen.add(s["id"])
        ms = [milestones[k] for k in s["ids"]]
        assert s["weight"] == sum(m["weight"] for m in ms)
        for r in routes:
            credit = sum(m["weight"] for m in ms if m["routes"][r]["status"] == "complete")
            assert credit == s["scores"][r]
            scores[r] += credit
    assert scores == {r: sum(m["weight"] for m in milestones.values()
                              if m["routes"][r]["status"] == "complete") for r in routes}
    return scores

if __name__ == "__main__":
    print(json.dumps(check(json.loads(Path(sys.argv[1]).read_text()),
                           json.loads(Path(__file__).with_name("crosswalk.json").read_text())),
                     sort_keys=True))
