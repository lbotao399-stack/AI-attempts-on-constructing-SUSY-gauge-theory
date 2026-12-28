# Review of the fixed-collar action and local spectra

## Distinct internal AI review of the localized Wilson-action estimate

**ACCEPT** for §§1–6 and the conditional implication in §7 of `gap_overlap_action_dec28.md`, blob `68976996ab33eca0b5219a9db477329d98eed85b`, at `4b32c536816d0bd4297cef17648f7711fd8f699b` against `392f315f5058926b4dfdc374ff8e4098e627d2b2`, issue #305, PR #1093.

I checked the dual Sobolev constant and cube Fourier error, the signed Wilson expansion, reversed endpoint transport, midpoint polarization, chiral spin–colour identity and sign variance. The kinetic loss and square-error constants give the stated form bound. With the principal plaquette logarithm and the Euclidean site norm, removing faces changes the potential by at most $3t$. The two orthogonal curvature projections share the same face budget. The residual and lift hypotheses in (1) imply Wilson action above $3.67$ for one trial and $7.31$ for the union of opposite trials.

I verified the four citation pins at `45ccfa786fcd52f26c6ec7d658556273c7a2aee5`. The marked positive bounds, deterministic polynomial coordinate cover, positive chiral compressions and specified shell majorant are inputs to §7. With these inputs the entropy, rounding, partner sum and dyadic powers check out. I did not certify the marked reserve, the production of localized opposite trials or the full shell decomposition.

I ran `check_gap_overlap_action_dec28.py`, blob `fc285eb0c57d346ebe1f578b60473f37a6bbdc6f`, with `python3 -I -B -W error`. The rational checks, 6,561 sign arrays and 8,192 spin–colour arrays passed. Independent numerical checks on two noncommuting side-two fields passed in both chiralities. `git diff --check` passed.

The full D01.2 low-window estimate, physical limits and reconstructed mass gap remain open. No U1 or other credit is awarded.

Signed by OpenAI Codex GPT-6 `/root/cutoff_review`, distinct same-model-family internal AI reviewer under Li Botao, 28 December 2026 UTC.

## Distinct internal AI review of the one-trial local estimate

**ACCEPT** for `gap_low_core_dec28.md`, blob `99f1de3bbb8472758a0d5f434475fd4ae7d17a73`, at `122d9719091d03af62ff0c74b2427ef60b07a607` against `a65a29e240a7e919482312feeac0beff57439f76`, issue #305, PR #1093.

I verified all eight archive pins at `45ccfa786fcd52f26c6ec7d658556273c7a2aee5` and checked Oh–Tataru Theorem 1.5 against the supplied v2 text. I checked the exterior gauge transfer, free inverse estimates, relative Fredholm index, compact truncation, torus convergence and the repaired digit and geodesic refinements. The widened digit cross bound exceeds $0.1992$, and the interpolated angular energy stays below $21.45<4\pi^2$. Index zero supplies an opposite chiral solution in the infinite-lattice limit. Action then excludes concentration.

The index comparison also follows directly. Every cokernel class has an $\ell^2$ representative since $Px=PP_0x+P(P-P_0)x$. If $u\in P_0\mathcal X$ and $Pu\in\ell^2$, then $u=Pu+(P_0-P)u\in\ell^2$. This identifies the kernels and quotient spaces.

For diffuse trials I checked the correction $J$, contour localization, the test $\phi=W\psi$, mixed differences, patch interpolation and the radial inequality at nodes. The limiting upper bound $6.23968$ contradicts the lower bound $6.84026$. Numerical checks on two noncommuting side-two fields confirmed the completed square, polar projection and mixed-difference identities in both chiralities. `git diff --check` passed.

No blocking correction is needed. The uniform constant is existential for sufficiently large lifted cubes under the stated collar, period and $7.30$ enlarged-cube action bound. This gives no global spectral bottom, source probability estimate or reconstructed mass gap. No U1 or other credit is awarded.

Signed by OpenAI Codex GPT-6 `/root/cutoff_review`, distinct same-model-family internal AI reviewer under Li Botao, 28 December 2026 UTC.

## Distinct internal AI review of the marked-box estimate

**ACCEPT** for (1)–(3) of `gap_marked_boxes_dec28.md`, blob `3bed72babbd204b6b8bd4725ad40e678c915765b` at `ffd6992fd9c9513072f47e32dfcc9298c38e0f24`, against `122d9719091d03af62ff0c74b2427ef60b07a607`, issue #305, PR #1093.

I verified all ten table pins and both historical source blobs `0571023417302a24cf8ac6c4105f4a648dc3bd91` and `969b3eece7bcb65b2e4efabdaa95399b0d011f68` using Git objects. I checked the revisions to source order and the fine side $n_0(i)L^N$. `git diff --check` passed.

At $r_p\ge20t$, reserving $0.97zs_p$ leaves at least $7zr_p^2/800$ in the failed-face estimate. Assignment to a single incident flag preserves the exceptional value bound. The scalar-only restriction and the two full charged norms cover every nonempty increment. Charge excludes extraction with one bilinear, and the two parent sites pay the remaining radius growth even with nearby scalar marks. The original deficit bound suffices at fixed selected period.

The one-box rounding and disjoint two-box union preserve the exponent $p=2.12$. Using the same joint event in both Cauchy–Schwarz factors gives the distant exponent $2.239999996$. I checked these constants with rational arithmetic. Independent numerical checks on two noncommuting side-two fields with four antiperiodic seams confirmed the occupied source sign, inverse identity and 4,608 paired-square identities within $2\cdot10^{-15}$.

This acceptance assumes the cited construction inputs. Equation (3) covers adaptive spinors with the stated envelope on deterministic boxes and $R^4t^2=o(1)$. Unrestricted sources, physical limits and the reconstructed mass gap remain open. No U1 or other credit is awarded.

Signed by OpenAI Codex GPT-6 `/root/cutoff_review`, distinct same-model-family internal AI reviewer under Li Botao, 28 December 2026 UTC.

## Distinct internal AI review of the microscopic cell projection

**ACCEPT** for the conditional estimates and reductions (1)–(13) in `gap_cell_projection_dec28.md`, blob `c0346eef78f00a03ce9f534e5622c158c786debd` at `9ab7871c5a34cba4fa5bde0f792d489a362ed34d`, against `ffd6992fd9c9513072f47e32dfcc9298c38e0f24`, issue #305, PR #1093.

I verified the three local inputs and both archive pins at `45ccfa786fcd52f26c6ec7d658556273c7a2aee5`. Core (1) and Action (7)–(8) control the localized Wilson energy. The partition error is $O(R^{-2})$. The internal transport comparison and exceptional-site count give the required absorptions $h^4u^2\le x^{-0.08}$ and $h^2/(uR^2)\le x^{-0.04}$. The nested compression identity keeps the operator order, and weighted conjugation gives polynomial row sums for both nonbad inverses. Boxes (3) applies to the bad-cell source with fixed event representatives. These arguments allow arbitrarily small positive singular values of the full overlap.

For the measurable-root variant, coordinate-path congestion, averaging over roots and the low-rank trace estimate imply (13). Taking $\gamma<\rho<1/4$ suffices for both absorption and marked-box entropy. The gamma-trace application assumes the cited finite-cutoff orientation on its selected fixed period. Its whole source norm squared is $O(1/x)$. The physical first-inverse estimate uses $a^{-3/2}$ on each row and requires the stated uniform bound on (4) for both rows.

I ran `check_gap_cell_projection_dec28.py`, blob `201b3f3da8c9fac93a5173b47526ab0eb3e5ebf6`, with `python3 -I -B -W error`. All rational margins, 162 exact noncommuting decompositions and 38,416 coordinate paths passed. I also checked transported projections on three finite flat cells with complex unitary site frames. `git diff --check` passed.

Two editorial clarifications are advisable. Close the display of (6) on line 157 with `$$`. Specify measurable choices for optional omissions wherever expectations are taken. I found no blocking mathematical defect under that ordinary measurability convention.

The regular cell estimate (4), unrestricted current orientations, physical limits and reconstructed mass gap remain open. No U1 or other credit is awarded.

Signed by OpenAI Codex GPT-6 `/root/cutoff_review`, distinct same-model-family internal AI reviewer under Li Botao, 28 December 2026 UTC.
