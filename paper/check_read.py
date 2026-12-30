#!/usr/bin/env python3
"""Match a recorded cold read to its text, table, questions and grading record.

This checks provenance and arithmetic. It cannot assess an answer's physics.
"""
import hashlib
import json
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent


def check(record):
    for k, name in (("pdf", "main.pdf"), ("tex", "main.tex"), ("status_table", "status_table.tex"),
                    ("key", "questions.json")):
        if hashlib.sha256((HERE / name).read_bytes()).hexdigest() != record[k]:
            raise ValueError(f"cold read predates {name}")
    qs = json.loads((HERE / "questions.json").read_text())
    prompts = "".join(f"{i}. {q['question']}\n" for i, q in enumerate(qs, 1))
    if (hashlib.sha256(prompts.encode()).hexdigest() != record["prompts"]
            or prompts.encode() != (HERE / "blind-questions.txt").read_bytes()):
        raise ValueError("different questions given to reader")
    evidence = (HERE / record["evidence"]).read_text()
    rows = re.findall(r"^\| (\d+) \| (.*)$", evidence, re.M)
    if [int(i) for i, _ in rows] != list(range(1, len(qs) + 1)):
        raise ValueError("expected one response per question, in order")
    lost = [int(i) for i, row in rows if row.startswith("**Incomplete.**")]
    if (lost != record["incomplete"] or len(rows) != record["questions"]
            or len(rows) - len(lost) != record["correct"]):
        raise ValueError("grading record and responses differ")
    print(f"Matched article, table, key and prompts. {record['correct']}/{len(qs)} recorded.")


if __name__ == "__main__":
    local = json.loads((HERE / "reviews/663efb847-cold-read.json").read_text())
    check(local)
    parent = json.loads((HERE / "cold_read.json").read_text())
    if parent["tex"] != local["tex"] or parent["questions"] != local["questions"]:
        raise ValueError("the two readers did not receive the same article and question count")
    print(f'Parent record for this source: {parent["correct"]}/{parent["questions"]}. '
          'The external report is not checked by this script.')
