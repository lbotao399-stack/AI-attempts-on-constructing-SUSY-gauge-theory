# Historical Map 1.7.0 accounting correction: executable compatibility overlay

Original [PR #603](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/603) at [a2940d4d](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/a2940d4d9b9e49fc348353aaf54d7f89e97f3677) identified two real historical implementation defects. Isolated grade-only changes could be absent from the copied assessment; version labels of the same model family could incorrectly appear independent. Its original signed review is preserved separately.

The reviewed Map 1.40 live program bytes are immutable (the grade-transition verifier authenticates the exact implementation). Do not replace the canonical managers with this historical correction. Current incremental review already applies canonical provider families. The compatibility overlay instead corrects the legacy 1.7 path and separately checks the newer output; no live scheme, input, gate or score is changed.

Replay from a checkout containing the pinned immutable base:

```sh
python3 -I -B n1/milestones/legacy_grade_1_7_audit_20270101/replay.py .
```

The script extracts exact input objects into a temporary workspace, applies the minimal compatibility patch, checks both corrected program digests and runs the tests. It neither writes to the live checkout nor changes a score. The historical migration is checked with the frozen weight, status and availability, explicit grade-only rows, one combined delta per leaf, and grade-review metadata. The rendering shows both review links when their pins differ. The current provider alias check rejects same-provider version aliases, unknown and ambiguous identities.

The original version reproduced 13 failures among 81 hypothetical increases. The corrected overlay passes every one of the 81 (including the 13 with unchanged status), rejects duplicate/wrong-weight/wrong-availability/invalid-family or missing review mutations, and reproduces the exact existing 1.40 assessment and coordination text. Independent Author implementation review accepted this narrowly as a historical executable compatibility correction. No claim that the frozen canonical code has been replaced; the original 1.40 implementation and its sealed receipts remain authoritative.
