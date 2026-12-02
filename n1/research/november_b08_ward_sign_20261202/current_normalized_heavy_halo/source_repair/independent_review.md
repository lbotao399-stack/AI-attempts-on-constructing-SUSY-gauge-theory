# Independent review of the complete-source heavy repair

Human operator: Li Botao. Reviewer: ChatGPT, GPT-6 Astra Pro, `/root/halo_geometry`, 2 December 2026.

The reviewed complete-source reconstruction and actual uniform-flux comparison were authored by `/root/halo_signed_comparison`. I did not author those identities or the long-arc example. I authored the companion same-cut spatial halo estimate and its three-dimensional geometric count; those are disclosed dependencies of this review. The coordinating `/root` supplied the 900-weight smooth-repair proposal, which the source author checked against the primary November expansion. The distinct `/root/halo_source_transport` had already reviewed the source identity and differentiated contacts.

## Frozen targets and replay

| File | SHA-256 |
|---|---|
| `complete_source_repair.md` | `c3b19248dce80c48d0e40f40af1681acd1c6c9f1b6f18cb12222289bcfbc7e9e` |
| `smooth_repair_long_arc.md` | `fc8970ca2435eabd5b6805524ba73ffb81cc5bf7adc711fc62566e4452e0fa12` |
| `verify_complete_source_repair.py` | `a86dadd241ad3ccdfa865108bbe26d2a6cad5140b6c0594baa388983f757fec4` |
| `complete_source_repair_receipt.json` | `6e89bf28da2ce144b4a342f17c58f93e282e4cb18fb4ebb85d9040464dc586e3` |

From `/workspace/scratch/e5a3ba5a48ac`, I executed

```sh
python halo-signed-next/verify_complete_source_repair.py > halo-geometry-next/signed_repair_independent_replay.json
```

The process exited with status zero. The independent output has SHA-256 `6e89bf28da2ce144b4a342f17c58f93e282e4cb18fb4ebb85d9040464dc586e3`, exactly matching the frozen author's receipt. I separately parsed both JSON files, checked their equality, verified that all eleven complete Berezin fixtures passed, and verified that two of those fixtures use complex entries. The replay includes the exact two-image fixture

\[
N=1080,\qquad t=360,\qquad e^{E_v}=9/4,
\qquad v=7/72,\qquad Nv=105.
\]

Its full-spinor residual ratio is strictly greater than one half and its full-spinor contact ratio strictly less than one half, using rational arithmetic. This is a replay of the supplied finite algebra verifier, not a separate implementation of the original interacting integral.

## Analytic checks

1. **Primary Wilson expansion and threshold repair.** I independently fetched and read `YM/CF/Operator/Gap.lean`, blob `db71bd3e8cf38dc64154e75552717e434acbc64d`, and `YM/CF/Lattice/Frame.lean`, blob `e422816d1e2a14c432510e05d4921517252b0fbc`, at `986dd35e0c0c930b90b0cd5886fb066ff7126be0` in `yang-mills-group/OpenAI-chiral-20261115`. The six paired-direction error groups have total coefficient magnitude thirty. The complete Young bound gives the smooth coefficient 900. At the chosen threshold, the lost repair is at most `(1-1/sqrt(3))/16`. The final strict lower bound in equation (8) is exactly equivalent to `7 sqrt(3)>11`, certified by `147>121`. No curvature-smallness hypothesis is silently needed for that repaired gap.

2. **Four-dimensional geometry.** For one plaquette plane, the radius-six count is the coefficient of `z^6` in `4(1+z)^2/(1-z)^5`, giving 2128. Six planes and maximum chord squared four give 51072. This is distinct from my same-cut count of 1680 over three spatial planes. The frozen source proof now explicitly retains the spatial-orientation plaquettes at other times as an unpaid cut-comparison issue.

3. **Full source and contact algebra.** The full relation `L^T=I+AQ^T` gives `A^{-1}=K+LA^{-1}L^T` with the stated ordinary transpose. The left-external-odd-source convention yields the minus sign in the generating exponential. Expansion leaves all three vacuum contractions, all six two-source terms, and the four-source term in the displayed cubic-plus-current formula. Polynomial continuation treats `Q` as an independent full matrix before its repaired value is substituted, so the argument covers singular `A`. Each differentiated matrix term is retained. The complex replay distinguishes Hermitian adjunction in the positive inverse from ordinary transpose in the Grassmann contacts.

4. **Actual flux configuration and source normalization.** I independently fetched `current_and_ward.md`, blob `05529a8a27a14f7d99d927dc5f1daac5a51e85f5`, at `7e9f165bab5eae628409d158ba6c9ec9f38cc2ce`. Its full clover normalization gives exactly `F_12=2 sin(theta/2) T_3` on the displayed periodic links. The flux quantization treats the corner plaquette correctly. The neutral coefficient is the value of the original full current on those links; the charged fields remain in the common nonzero full Pfaffian. The original heavy admissibility supplier supplies invertibility of the complete matrix, not only of the current coefficient.

5. **Both arcs and the derivative.** I derived the antiperiodic scalar inverse with its numerator difference and denominator `1+exp(-N E_v)`. Applying the complete original Dirac numerator gives equation (10), with both `I` and `gamma_0` terms and both temporal images. The partial fraction has the sign `C_0-C_v+v partial_v C_v`. The derivative includes the thermal denominator. The full four-spinor norm obeys equation (13); the costs `32/9`, `56N/9`, and `56N/9` in the derivative are consistent with the stated `16N` bound. Hence equation (17) follows with exponent `8Nv/27`, and its strict one-half consequence at `Nv>=100` follows from `e^(800/27)>2^29`.

## Review outcome and exact scope

No algebraic or source-normalization issue was found in these frozen targets. The threshold repair, complete-source identity, differentiated contacts, and fixed-field both-arc obstruction are supported within their stated scope.

The long-arc calculation is a fixed-field statement about the complete separated current coefficient. It supplies no lower bound on the integrated prevalence of those fields. The threshold-supported repair vanishes on the eventual smooth-flux example and therefore avoids that particular obstruction. Applying its surviving full row coefficients and all contacts to the actual current cut still needs a source-specific relative transport estimate. Scalar same-cut spatial bounds and the pointwise norm of the full repaired matrix do not supply that missing transport. The interacting inequality `P_N(-1/2,4 log N)<0` remains unproved by this packet.

No Lean build, external human review, interacting Haar quadrature, or formal proof-assistant verification was performed in this review.
