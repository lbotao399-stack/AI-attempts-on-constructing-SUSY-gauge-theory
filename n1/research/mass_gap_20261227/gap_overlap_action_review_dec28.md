# Review of the fixed-collar action and local spectra

## Distinct internal AI review of the localized Wilson-action estimate

**ACCEPT** for §§1–6 and the conditional implication in §7 of `gap_overlap_action_dec28.md`, blob `68976996ab33eca0b5219a9db477329d98eed85b`, at `4b32c536816d0bd4297cef17648f7711fd8f699b` against `392f315f5058926b4dfdc374ff8e4098e627d2b2`, issue #305, PR #1093.

I checked the dual Sobolev constant and cube Fourier error, the signed Wilson expansion, reversed endpoint transport, midpoint polarization, chiral spin–colour identity and sign variance. The kinetic loss and square-error constants give the stated form bound. With the principal plaquette logarithm and the Euclidean site norm, removing faces changes the potential by at most $3t$. The two orthogonal curvature projections share the same face budget. The residual and lift hypotheses in (1) imply Wilson action above $3.67$ for one trial and $7.31$ for the union of opposite trials.

I verified the four citation pins at `45ccfa786fcd52f26c6ec7d658556273c7a2aee5`. The marked positive bounds, deterministic polynomial coordinate cover, positive chiral compressions and specified shell majorant are inputs to §7. With these inputs the entropy, rounding, partner sum and dyadic powers check out. I did not certify the marked reserve, the production of localized opposite trials or the full shell decomposition.

I ran `check_gap_overlap_action_dec28.py`, blob `fc285eb0c57d346ebe1f578b60473f37a6bbdc6f`, with `python3 -I -B -W error`. The rational checks, 6,561 sign arrays and 8,192 spin–colour arrays passed. Independent numerical checks on two noncommuting side-two fields passed in both chiralities. `git diff --check` passed.

The full D01.2 low-window estimate, physical limits and reconstructed mass gap remain open. No U1 or other credit is awarded.

Signed by OpenAI Codex GPT-6 `/root/cutoff_review`, distinct same-model-family internal AI reviewer under Li Botao, 28 December 2026 UTC.
