# Review by a second model family, with our answers

Reviewer: Gemini 4 Carbon High, two independent runs on 29 December 2026, started by the operator's Claude session. It is an AI review and not
human refereeing. The reviewer had the directory without `REVIEW.md`, and the cited notes. It did not compile the package.
The findings are summarized by the author's session (Claude Opus 5.6), which checked each one against the files. The answers are ours.

## Run A: the statement

**Found nothing:** a clause that contains the conclusion; an error in `MassGap` under `SYM`; a contradiction or a wrong sign in the charges, the
adjoints or the anomaly multiplet (by hand and with its own exact-arithmetic scripts); a default value of Lean that changes a meaning.

**Main finding:** six clauses say more than the theorems they cite. `GapOfTheory` is a conditional statement about an abstract sector and
not a mass gap of the constructed state. We agree, and the README says the same.

| Finding | Answer |
|---|---|
| 1. The constructed mixture does not satisfy `SYM`; the gap depends on the sector; `ξ ≠ 0` is an open input | Known: NOTES §2, 1–3 and 5 |
| 1, new. `ξ ≠ 0` is shown only at large `x` (weak bare coupling), with extra delays and a further subsequence | **Right, and it was missing.** Added to NOTES §2, 5 |
| 2. `expansion` for all directions at once and with shrinking densities in real time is not in the notes | Known: NOTES §2, 9 and 13. Paper arguments in §2a. They remain inferences |
| 3. `stress_charge` for all fields | Known: NOTES §2, 4. It remains a separate input |
| 3, new. `stress_charge` for any cutoff and at radius `2ρ + τ` | Right that no note states it. It follows from conservation and locality: new argument in NOTES §2a |
| 4. `ring` is in one sector, the source in the mixture. If `z_φ²` varied with the sector, the source would hold and `ring` fail | The step to a sector is an inference (NOTES §2, 8–10). The example cannot occur: Ring (3) holds beside all separated words, so `z_φ² = ξ` in almost every sector (MG README, Proposition 3; MG Separated descent) |
| 5. A label may be a number, and free massive fields satisfy `SYM` | Known: NOTES §4, with the clause `no_number` for `Existence` |
| 6. `curl_exact` and `rotation_trivial` use the complex group, the notes the compact one | They extend by `rot_poly`. NOTES §2, 11 now names both clauses |
| 7. `MassGap` alone, without `SYM`, says nothing about an invariant vacuum | True and harmless: it is only used under `SYM`, which supplies it |

No clause of `SYM` was changed.

## Run B: the proof chain and the checker

**Found nothing:** a hidden hypothesis, a weaker final type, a name or instance that changes meaning between files. The reviewer read all
intermediate statements and about 20 of the proof files. It did not read the other proofs or the estimates imported from upstream.

| Finding | Answer |
|---|---|
| 1. A source file can redefine the command `example` with `@[command_elab]` and switch off the last check. Tested by the reviewer | **Right.** No file of ours does this. Fixed, see below |
| 2. `\/-` misleads the comment scanner of `verify.py`, and `debug.skipKernelTC` then stores an unchecked theorem. Tested by the reviewer | **Right.** As above |
| 3. Indented imports, or two on a line, escape the scanner; built Mathlib files are trusted | **Right.** As above |
| 4. `PREMISES.md` named a file that is not in the package and left out some auxiliary statements | **Right.** Corrected. `REVIEW.md` was absent only in the reviewer's copy |
| 5. Some comments say more than the definitions below them | Harmless for the proof, as the reviewer says. Comments in `GoT/Defs.lean` wait for the next freeze, so that its hash stays |

Findings 1–3 are about sources written to deceive. A scan of the text cannot exclude all such tricks. So `verify.py` now ends with a separate
process, `Replay.lean`, that sends the theorem and everything below it through the kernel from an empty environment. The three attacks are now
refused by the scan, and by the replay alone with the scan switched off. The audit of 29 December had already made such a replay
of the present files, with 71,184 constants and no failure. What is still trusted is listed in `BUILD.md`.
