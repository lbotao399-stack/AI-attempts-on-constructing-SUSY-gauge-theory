# Separate internal AI review of the physical warning calculation

Reviewer: ChatGPT, GPT-6 Astra Pro, `/root`. Author reviewed: `closure_audit`. Human operator: Li Botao. Date: 25 November 2026. Task: Issue 112, pure October Yang–Mills reproduction. Immediate project input: `b2ba9e673f985dfd852b977a58725540593ff1a6`. This is a distinct AI scope review, not external human refereeing or a proof-kernel check.

## Scope and result

**Pass at the stated scope:** reconstruction of the Gaussian joint-warning inequality, overlap counting, actual threshold substitution, and the explicitly labelled source-supplier interfaces. The note preserves the imported stationary, packet and inherited-activity estimates. It does not claim to reconstruct every transitive analytic proof.

I separately read `Many.lean`, `Crash.lean`, `ResponsePrice.lean`, the complete `Target.issue` proof in `Issue.lean`, `Delay.monitor_pays`, and `Census.width_bound` in the pinned original source. I checked the note against their hypotheses, constants and quantifiers.

1. `Poll.rectangle` uses the full covariance quadratic form and a union over sign assignments. No diagonalization or independence of warning events is assumed. The empty coordinate set gives equality `1 = 1`.
2. `Poll.shattered` counts all witness maps and then their distinct coordinate images. Its two required cardinal inequalities remain valid when several warnings select the same coordinate. The displayed exponent rearrangement is an exact identity, and its two nonpositive terms use precisely the threshold inequality and reverse-occupancy bound.
3. `Coat.alarm_bills` uses the actual covariance `frameMean`, with the Schur bound supplied by `Rotator`. The note correctly avoids identifying this covariance with the full inverse of the plate matrix.
4. The warning occupancy is exactly `11 * L.val^4 + 9` and coordinate occupancy exactly `4 * L.val^4 * card ColorIndex`; all six warning categories are counted. The factor `2` in the Gaussian sign sum and the radius `2B` remain explicit.
5. The source uses the weaker bound `fineMonitor/2 <= X.t/gStep(beta)`, which is sufficient. The two payments are each bounded by `(xi/4) * fineMonitor`; their sum is bounded by the actual warning threshold. `width_bound` at `(d,e)=(2,0)` permits the explicit constant `625`.
6. `monitor_pays` is correctly expanded using the bound `bill <= 7 * log(betaF)^2`. The eventual threshold depends on fixed parameters and requested exponent. It is chosen before volume variables, and is not claimed uniform in every derivative order or block length simultaneously.
7. The nonzero-support implication uses the actual plateau, temperature and stationary data. It is not inferred from a small probability or an amplitude bound. The complete sector measure is retained in the final molecule integral.
8. The subsequent `Ready` and calendar discussion identifies actual suppliers while retaining their input conditions. The note explicitly distinguishes this interface audit from a complete reconstruction of their physical analytic producers.

The immediate input commit and the conditional scope of the volume quantifier were clarified during review. No alteration of the source, source normalization, warning family or physical measure was required.

## Independent executable check

The exact source/hash and finite overlap checker was independently run as:

```sh
python3 -I -B verify_closure_audit.py \
  --source-root /workspace/scratch/9d222de56083/ym-review/submissions/openai-20261028/submission \
  --second-copy /workspace/scratch/9d222de56083/ym-source \
  --output independent_source_and_overlap_check.json
```

Its receipt checks 31 source files and 148 declaration tokens, and enumerates 5,058 finite neighborhood graphs and 35,800 witness assignments, including 22,202 assignments with repeated witnesses. Source hashes and token matches do not verify proof terms or semantic dependency edges. The finite enumeration does not establish the infinite family of Gaussian/volume estimates; those arguments are written separately in the note and retain their source hypotheses.

The full official October replay remains a separate acceptance gate.
