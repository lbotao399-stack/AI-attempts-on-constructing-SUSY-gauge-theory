# Independent review of the MovingObserver formal extension

**ACCEPT as conditional finite-stage implications and a replay extension.** Issue 305, task `overlap-adjoint-20261205`, PR #1699. I reviewed all 21 new Lean sources and `verify.py` at `862bf0d1ddd68dc867373be171450137a034077d`, MovingObserver tree `c938f278b4aab7a5c8131d076f2bb1264a4c5168` against `9b319a5cb576228002fdf0f16cf2ffa1d66fcb87`. The six written proofs are unchanged from `d773030182e7375a5b4a6ad6c15dd214901c8e85`. I reviewed those proofs separately. This receipt concerns the new finite results, their precise inputs and the verifier. It excludes subsequent changes, the separate exact-test program and any grade decision.

## Formal coverage

1. **Cut, kernel, Gram and polar.** The low cut includes equality of the original squared energy with $\mu$. For $Bv=0$, contraction on the full domain applied to $Ev-\varepsilon v$ and the low bound on $Ev$ imply
$$
 (1-\varepsilon)\|Ev\|^2
 \le (1-2\varepsilon)\|Ev\|^2+\varepsilon^2\|v\|^2.
$$
   This gives $\|Ev\|^2\le\varepsilon\|v\|^2$ and hence the whole-kernel lower bound $(1-\varepsilon)\mu$. The restriction to any regular cutoff in HiddenGap follows afterwards. Gram and Polar handle zero eigenlines, prove the partial isometry and identify the complementary projection. They do not require a positive least eigenvalue on the full output. The physical squared scale is $\exp(W)/b$.

2. **Data and the variance estimate.** Variance, Loss and Edges use the path probabilities on the actual fine site and path label. The $b^4$ column identity charges irregular roots only to the covered sites. Summing the direct comparison over $b^4$ children and interchanging the edge sum uses the weighted incidence bound $A b^2$ once. Local splits an arbitrary localized spinor at squared cutoff $\nu$. Trace and Height identify the actual spectral mask, commute whole heights through the centered inverse, and prove the row bound with factor $4\mu$ when $m^2\le\mu\le1/2$. For the data of MovingData the resulting mass cost is
$$
 \eta=M+k\bigl(2CK+4(J+K\mu)/\nu\bigr).
$$
   The threshold field asks for $\eta+A[b^2(28\mu+120\delta_0+\eta)+b^4\delta^2]\le\varepsilon$. The proof derives the variance deficit and both Gram and kinetic floors. No product lower bound is assumed. Constructing Data for the actual chain still requires the box counts, concentration, commutator, gradient, direct transport, incidence and numerical threshold estimates. The fields permit these data on any qualifying draw. They do not construct the nonlinear clipped paths or prove their probabilities.

3. **Tilt, Probability, Stage.** The mass recursion gives $L^r w_r\le2LPm$ and total cost at most $4LPm$, with the divided-vacuum estimate supplied separately. These scalar lemmas do not instantiate the field expansion. The per-coordinate integrated tilted moment and its integrability remain hypotheses. The marked sum uses all $12 n^4$ original spin-color-site coordinates. The failure bound on the original positive sea is the geometric exception probability plus $48n^4\mu rP/M$. This follows from stage probability and admission for the prescribed Haar pushforward and positive residual mass. The sufficient test uses the **full marked sum**, which majorizes the hot trace. Its exceptional event can be larger than the written trace exception. Failure measurability has separate Dirac and observation measurability premises. The weighted estimate requires an integrable restriction and an almost-everywhere upper cap.

4. **Solve, Filter, Inverse, Rows and Source.** The multiplier $e/(e+h^2)$ is a self-adjoint contraction and is at least $1/2$ above the closed cut. The unseen low fraction at most $1/2$ gives compression coercivity $1/4$. Finite-dimensional injectivity yields an inverse on the true kernel with norm at most four, hence one linear reading of norm at most five. The adjoint row conversion puts the multiplier on the correct side. The scalar inequality
$$
 (2h)^2\left(\frac{c^2}{c^2+h^2}\right)^2\le c^2
$$
   and the whole-height inverse identity yield $2/h$ for the omitted raw and centered rows, including zero height. The four physical flags inherited from SeaPhysical and SeaFlags retain the centered factor $1-m$, unit, both or neither. The line estimate sums the absolute differences at cost $12/h$ times both row norms. This common bound also covers the unit flag. The sharper separate unit constant in the written argument is unnecessary here. Earlier applies to the adjoint of any actual left multiple of the moving product. Fallback is the original input projection. Readable supplies a lift through the normalized adjoint preserving the chosen row norm in both branches.

5. **Choice and Words.** The measurable event in select_reading is independent of the word and mask. One function of the draw works almost everywhere for every row, with all allowed regular thresholds simultaneously off that event. The choice proof does **not** prove that function measurable or identify it as a Borel matrix formula. The Readable interface retains the norm, lift, fixed rows and inverse-price facts. It does not assert chirality, reality or gauge covariance of every possible witness. The induced joint variation in joint_price uses all plans and height tuples, the same flags, and general bounded joint weights and cells. For $2d$ ordinary ends of norm at most $R$ the coefficient multiplying the rate is
$$
 \#\mathrm{plans}(d)\,W\cdot(5R)\bigl((5R)^2/m\bigr)^{d-1}(2dR)
$$
   for $d\ge1$, and zero for $d=0$. The integrated majorant costs this coefficient times $2/h+e/m$ for exceptional mass at most $e$. The actual error integral explicitly requires almost-everywhere strong measurability of the error. Passing in the physical row caps, unchanged incidence and contact costs, finite exterior lists, measurable choices and the delayed common onsets remains separate. The finite theorems give no fixed-stage kernel bound or growing-dimensional exterior estimate.

## Independent checks

The isolated source-only run passed with 21 new modules and 91 new theorem reports, 206 modules and 1,250 reports overall. I checked the new Lean and verifier bytes against the exact revision, the imports and the one-to-one theorem reports. The verifier authenticates the written input tree, signed review, linked sources and prior packet, permits an appended README, and checks the working Lean inventory. The exact revision above pins the reviewed new bytes. The inherited serial runner requests fresh research modules, trust zero, warnings as errors and separate individual and joint reports. I did not repeat or certify the author's clean Lean replay.

Eight in-memory negative tests rejected changed prior text, proof, receipt and outside input, missing and duplicate reports, a forbidden trust token and a forward import. Four malformed compiler-report cases were rejected. The intended README append was accepted. Independent rational checks passed in 2,612 scalar, path, measure and envelope cases. A further 16 signed joint-cell cases used 4,052 pairing and height assignments at degrees zero through three, with both reading branches, two positive masses and four heights including zero, the closed cutoff and one. These tests check finite algebra, without supplying the physical analytic inputs.

Signed by OpenAI Codex GPT-6 `/root/single_mark_review`, separately assigned AI reviewer under Li Botao, 29 December 2026 UTC. I share the author's model family and human operator and did not implement this extension. This is an internal source review without human or cross-family endorsement.
