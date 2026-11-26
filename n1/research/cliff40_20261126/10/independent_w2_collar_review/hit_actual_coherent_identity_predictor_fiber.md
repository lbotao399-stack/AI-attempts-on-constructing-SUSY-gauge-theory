# Original #156/#167 StepData: one exact coherent identity fiber, not a fixed-terminal integral

Authenticated October release at `b379615f559643d30b49fb2e05e1efb83d755fc8`:
- `YM/RG/Block.lean`, blob `b5b53828c5fb3fe94e1a69a4b0a24625371290ad`: noncomputable StepData and its exact normalized tagged kernel. Patch and kernel are parameters.
- `YM/RG/History.lean`, blob `33365810cb4e12dac569e2e3b8d5436268614c0f`: `Calendar.op` instantiates StepData from **supplied** calendar data; `Fits`, `BlockControl`, lawful `Rep`, and selected `History` are separate hypotheses/data.
- `YM/Extra/SOURCE_HISTORIES/Replay.lean`, blob `cbd79f2e536791c9fcc5ad2668dbc69e537e3d39`: a theorem for a supplied `History` with hypotheses, not an executable numeric StepData or fixed-terminal Wilson–Majorana integral.
- [#156](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/156) head 99659dfc: marked-chart recipe and analytic/fixture checks, asks for actual marked activity.
- [#167](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/167) head 4554ba9c: actual 144→48→16 transfer, concrete U,V alignment fibers and polynomial matrix checks, but no pinned V2 with both numerical StepData/Calendar instances. This search is bounded to these sources; not an assertion no private instance exists.

## What is exactly evaluable without selecting a new patch/calendar

At the coherent identity comparison (U=V=I) in #167 Eqs. (21)–(29), every historical fine path is identity for the **gauge** predictor: fermionic temporal signs do not belong to those gauge path products. The site objective has zero cost at the constant anchored frame. If a best frame is selected, all its pair costs must vanish (weights positive); pair travel is identity, so it is constant and its anchoring forces identity. Any axial fallback is also identity. Hence every shifted connector is identity, the best bond mean is identity, and each fallback bond connector is identity. The result is independent of radius, tie selection and tag masses, assuming the original normalization keeps these masses summing to one.

Take any unspecified terminal field \(V_2\) as a variable, make the original real ordered first mark on just bond b by \((V_2)_b(z)=e^{zA}(V_2)_b\), and keep \(k_2=\beta_2\mathrm{penalty}_2\) symbolic rather than assigning missing parameters. On this original coherent fiber, with \(\tau(M)=\Re\operatorname{tr}_2(M)/2\) and \(s(k)=\int e^{k\tau(M)}dH(M)\), the actual second kernel and its first score are exactly
$$
 K_2^{\rm g}(V_2|I)=\prod_b\frac{e^{k_2\tau((V_2)_b)}}{s(k_2)},\qquad
 \partial_z\log K_2^{\rm g}\big|_0=k_2\tau(A(V_2)_b).
$$
The same logic applies to the first kernel between the two identity fields. For the **original bare** source leg \(E=\sqrt3\widetilde F\mathcal L^{-1}B^\dagger\) of #167 Eq. (19), fine and intermediate connections are held fixed; (E) has no (V_2)-dependence at fixed original F, because the second fermionic Q2 reads V, not V2. The unnormalized mixed coefficient of one such row mark and one terminal gauge-kernel score is therefore exactly the product \(E\,k_2\tau(A(V_2)_b)\) times the actual unmarked two-kernel scalar on this fiber. This supplies a constant-predictor analytic identity at the source-proven coherent point. It is not an evaluated matrix element for a named physical F row without an actual row specification; it is not the connected or normalized mixed coefficient. No V2, β, mass-dependent terminal convention or toy kernel was substituted.

The fiber is Haar-null. In the actual integrated W5 mixed response the predictors away from it, original label supports/convolutions and the derivative of the actual common signed normalizer are indispensable. A calculation at the fiber cannot bound any output integral or authorize C15 closure. The shortest missing data remain the two actual original StepData objects/calendar and one frozen terminal field/physical source row/ordered mark, then the signed complete same-law integrals. No remote modifications.

## Nonzero-measure neighborhood, uniform over eligible tags

Fix the **actual** patch radius \(r=(J+3)L\) for a step (not a selected number). Suppose every fine link is within fundamental operator chord \(\epsilon\) of I. An axial center-to-offset path has at most (4r) steps and original ordered offset-to-offset routes at most (8r). Telescoping therefore gives \(|W_{xy,k}-I|\le16r\epsilon\) for every pair/order in the [anchored minimizer bound](hit_stepdata_coherent_tube_rms.md). In that bound \(A,B_x,B_0\le16r\epsilon\). For \(\epsilon\) so small that \(16r\epsilon<1/\sqrt2\), every best frame obeys
$$
 |h(x)-I|\le 4r\epsilon+
 \frac{64 r\epsilon}{\sqrt{1-2(16r\epsilon)^2}}=:d_h(\epsilon).
$$
The actual reanchored axial fallback is \(\mathrm{axial}_t(0)^{-1}\mathrm{axial}_t(x)\) on two noncentral paths. Counting each at most \(8r\) gives \(16r\epsilon\), also below \(d_h(\epsilon)\); an individual center-to-offset length \(4r\) does not bound the reanchored product. The candidate connector therefore lies within \(d(\epsilon)=2d_h(\epsilon)+L\epsilon\) of I. Choose \(\epsilon\) smaller, if necessary, so \(d(\epsilon)<\sqrt2\). Then the normalized quaternion best connector mean is within this same radius (its scalar projection on I is at least \(1-d^2/2>0\), and normalizing a mean of unit vectors cannot reduce that projection). Every fallback stays within d as well. This argument controls all eligible tags independently of continuity of the minimizing tie selector or whether the best-vs-fallback class changes.

On this open near-identity field set, for every fixed terminal variable V2 and bounded gauge mark A, the actual tagged coarse score (S_b(U,V,t;V_2)) satisfies
$$
 |S_b-k_2\tau(A(V_2)_b)|\le k_2\|A\|_{\rm op}d(\epsilon).
$$
The same bound holds for the first derivative of the log of the **tag-summed** kernel, since its score is the real positive conditional tag average of these values. Uniform prediction chords also give \(|\log K_2^{\rm g}(V_2|V)-\log K_2^{\rm g}(V_2|I)|\le k_2 M_2 d(\epsilon)\) by pointwise likelihood-ratio domination against the common prediction I. These are score/kernel bounds at a chosen input relative to the identity fiber, not a small estimate on the full gauge support. For a physical source mark, the genuine normalized mixed response still needs its integrated support/connected terms and common signed denominator.

Product Haar measure on the open fine/intermediate link neighborhood is strictly positive. Impose additionally \(\epsilon<1/4464\) on both layers, together with the smaller patch-dependent conditions above. Then fundamental-to-adjoint comparison puts this neighborhood in the actual #167 coherent positive-Pfaffian tube. Both gauge kernels are strictly positive there; the reference and the bare joint integrand give that neighborhood positive mass for any fixed V2. It need not contribute materially to the whole integral, and this bare statement does not assume the sign of extra accumulated W. No V2 identification or numerical bucket weight is implied. In particular this does not close the unknown second-kernel weighted complement, actual calendar two-step admission, full physical denominator, or rooted \(\gamma_{11}\).

Independent audit checked the original gauge-noise sign and Haar normalization, all-tag/tie behavior, and the coarse source row with no direct terminal derivative. It also caught the noncentral two-path cost in the reanchored fallback. This is a validated source comparison, not a numeric Haar estimate.
