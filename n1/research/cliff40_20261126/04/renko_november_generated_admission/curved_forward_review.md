# Local verification of the curved forward results

**Input** `0a5c1507914a5cb185e5987fb022e9cd8f1ad7be` (PR #274). Work package cliff40-04, Wilson–Majorana C15. The assigned human owner is Renko6626. OpenAI Codex prepared these local research files. The following attribution refers to separate AI workers within this run. The scientific conclusions have not received external human review.

| Written result | Domain and physical output | Independent internal review |
|---|---|---|
| [Curved plaquette frame](curved_plaquette_frame.md) | First elementary bare step, inherited identity E6 scalar receipts. One set of covariant local labels for the integrated operator and priced original quadratic linear-source contacts on overlapping complex neighborhoods of inequivalent curved targets and their gauge orbits. Same-domain real pin gap in §6. | Codex geometric reviewer checked the actual October tag covariance, both fundamental lift signs, the common square-root branches, outer-leg and anchor costs and §6. The reviewer caught a spurious inverse-threshold factor in the draft. The final ordered-jet convention is W5 (4)–(5), including the threshold in the allowed directions and dividing by the factorial. |
| [Periodic curvature and the actual conditional integral](actual_curved_periodic_entropy.md) | Fixed first-step geometry. An entropy estimate with the signed bare conditional weight gives the operator gap and a canonical mixed four-source coefficient at every root on sufficiently small-curvature fields of bounded translation index. Without the index assumption the mixed coefficient survives near at least half the roots. | Codex source researcher derived the estimate. The separate geometric reviewer checked the trial law, ordering of deterministic and random vectors, orbit multiplicity, fine-block rank and repeated-source-site counts in (7)–(10). |
| [Massive histories and the sparse tube](actual_massive_history_tube.md) | Any nonempty finite sequence of the original untruncated gauge/fermion steps. At positive bare mass the actual averaged quadratic has a lower bound and exponentially weighted endpoint rows and columns. A phase estimate gives a common sparse complex domain around every real terminal field, with a relative conditional-body lower bound also at zero bare mass. | Codex positive-mass researcher derived the result. The separate source researcher checked the order of integration, the non-scalar contact at independent gauge stages, the Pfaffian sign, the sparse tube and the final-cell weighted estimates. An explicit intermediate or terminal insertion retains its joint-history expectation or its exact source pushforward. |

The second and third papers do not require the identity E6 scalar budget. The first uses it for complex locality and combines it with the second for a gap on the same curved open set. The third gives endpoint bounds across depths. A determining-support estimate after gauge integration on the full changing calendar is still missing. The methods and tested subset have no effect on the [existing C15 criterion](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/b1ad828db63243a62941cc7416fe970710ffc654/n1/milestones/catalog.md#c15).

## Replay

From the repository root, set the following working directory. Use Lean 4.36.0 on PATH or set `LEAN_BIN` to its binary. The original run used the Linux release, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, Python 3.12.14 and SymPy 1.14.0. The standalone Python verifier needs only the standard library. The two embedded symbolic checks use SymPy.

~~~sh
cd n1/research/cliff40_20261126/04/renko_november_generated_admission
set -e
set -o pipefail
"${LEAN_BIN:-lean}" -DwarningAsError=true -o /tmp/C15CurvedPlaquetteFrame.olean CurvedPlaquetteFrame.lean
python3 -I -B verify_curved_plaquette_frame.py
sed -n '/^```python$/,/^```$/{ /^```/d; p; }' actual_curved_periodic_entropy.md | python3 -I -B
sed -n '/^from sympy import Matrix/,/^PY$/{ /^PY$/d; p; }' actual_massive_history_tube.md | python3 -I -B
~~~

The compiled module emitted 19 axiom receipts (18 public theorems and one private lemma), using subsets of `propext`, `Classical.choice`, and `Quot.sound`. Two declarations have no axiom dependencies. No placeholders or custom axioms occur in this file. It imports only Lean. The algebra includes the orientation and equivariance of the two-face frame, the lift/endpoint calculation, the trial-energy slack and the massive-history lower bound and contact recurrence. Holomorphic integration, the entropy comparison and the full determining-support estimates are written proofs.

The exact verifier returned 6 rational torus fields, 192 plaquette conjugations, 288 frame-axis identities, 1,152 normalized adjoint edge-axis identities, 1,536 site-lift sign comparisons, 384 chart overlaps and 6 single-edge centre-defect negative controls. It also checked the native stencils, 13,824 centered-replica faces, 3,072 straight paths, 400 polar trace/price identities and 16 elementary contact depths. The entropy snippet verified the exact polynomial slack, the two distinct face traces and 1,296 geometric anchor counts. The history snippet checked 6 nonnormal Schur energy identities. These finite checks do not evaluate a thermodynamic integral.

The Lean author and exact-verifier author prepared separate artifacts. The lead repeated the compilation with an emitted `.olean` and ran all three Python checks. All four commands exited 0. As inherited-input checks, `verify_actual_frozen_chart_quadratic_tube.py` and `verify_actual_mixed_quartic_all_period.py` also replayed at this head, for 4,650 and 186,041 controls respectively.

| Artifact | SHA-256 |
|---|---|
| [CurvedPlaquetteFrame.lean](CurvedPlaquetteFrame.lean) | `9d6aab6e03e509e1fe3574d15bc4228e76e73b9f68dbf3c7329e60dfc2538a00` |
| [verify_curved_plaquette_frame.py](verify_curved_plaquette_frame.py) | `c873c5d9d6760f287fb035b99059a5c1c5bf9d4088f5af26bebb33b1dff282c3` |
