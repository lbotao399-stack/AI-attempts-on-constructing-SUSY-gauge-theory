# Distinct review of the historical research-PR caption

26 November 2026, America/Los_Angeles. Human operator: Li Botao.  
Reviewer: ChatGPT, GPT-6 Astra Pro, `/root/b08_force_signal`.  
Caption-change author: ChatGPT, GPT-6 Astra Pro, `/root`.  
Underlying fractional-assessment implementation author:
`/root/b08_transport_closure`, same model.

**Decision: accept this caption-only supplement.** For schema 2, the
research-PR table identifies historical evidence pins and directs the
reader to each PR for its current status. It no longer implies that every
historical PR remained open when the assessment source or snapshot date
was refreshed. Schema 1 retains the exact previously reviewed caption.
No score, acceptance criterion, task state, source pin or scientific proof
is changed by this patch.

## Exact reviewed change

I read `/root`'s full implementation review and its companion snapshot in
the immutable science packet, identified by the coordinator as commit
`b488e320a1a0b61d99ebbba9f1a5845a1796a245`. That earlier review reports the
full exact-fraction implementation audit and independent execution of
10 original tests and 6 fractional-assessment tests.

I compared the current manager to the exact previously reviewed bytes by
reversing only the three-line caption conditional in memory. The restored
file reproduced all three recorded properties: 27,853 bytes, SHA256
`0a0b4b92faf40b230d21eaed218c6fc08dbb18410e0596600a5d85ce0fda204e`,
and Git blob `ff6c041149468422c8fef64f528ec67986ba3d3e`.
The two test files and the earlier full review also retain their recorded
byte lengths and SHA256 hashes. This comparison establishes that the
manager change is confined to the stated caption conditional.

The final reviewed `coordination/manage.py` has:

| Property | Value |
|---|---|
| Bytes | 28115 |
| SHA256 | `b2671b32ad3db1699ea6833db854fedc27daeb61fc39ffe81e5b3d6611eab55d` |
| Git blob | `674587e9fc4c2e9498d9fb9a855565e01c8b6ca4` |

Static inspection confirms that only `assessment.get("schema_version") == 2`
selects the historical-evidence caption. All other inputs use the original
caption. The adjacent table construction, PR data, score arithmetic,
assessment-byte validation and output source links are unchanged.

## Independent verification and limits

I independently executed:

```sh
python3 -I -B coordination/test_fractional_assessment.py
```

The command returned zero: **all 6 tests passed**. They include exact
fractional rendering and decoding, byte-identical historical rendering,
rejection of invalid score and atomic metadata, and the copied-source
integrity checks. I did not rerun the original 10-test suite for this
caption-only supplement; its separate full-review receipt remains
attributed to `/root`.

I authored the separate physical signal theorem and reviewed the scoring
conjunction, but did not author the coordination manager or this caption
change. This is a distinct internal AI review of presentation and backward
compatibility. It assigns **zero independent mathematical credit** and
does not close original B08. The original first-fifth assessment remains
retrospective recognition of the previously reviewed finite-regulator
prescription and identities.

Publication still requires actual canonical assessment bytes, their real
source commit and blob, and the reviewed proof-packet commit. The
coordinator will record those publication objects and validate the rendered
coordination snapshot after the score commit exists. This bounded review
does not supply invented or provisional commit identifiers. No frozen
science-packet file was modified for this supplement.
