# Independent review of the correlated-warning derivation

Task: `october-pure-reproduction`, Issue 112. Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, `rg_closure_derivation`.
Author of reviewed note: separate agent `closure_audit`.
Date: 25 November 2026. Immediate project input: PR 113 at
`b2ba9e673f985dfd852b977a58725540593ff1a6`; original main input:
`682f6360f0271a86f725d44f710d76970e974520`.

Reviewed document: `audit/physical_warning_and_closure_audit.md`.
Reviewed SHA256:
`be11c4202dbc33a23db81fc5526f101bcd50149e8e07b6810889679dea80369e`.

Source: `yang-mills-group/YM@b379615f559643d30b49fb2e05e1efb83d755fc8`,
`submissions/openai-20261028/submission`; corresponding original archive
`yang-mills-group/OpenAI-YM-20261028@3456e5e75cf8d4cd558955a5c7638fba2d68f464`.

## Decision

**Approved for its stated scope.** The joint Gaussian calculation, witness-overlap
counting, exact physical threshold substitution and molecule-integral interface
agree with the inspected source. No material mathematical defect was found.
This review does not assert a fresh Lean kernel replay, a proof of every imported
stationary estimate, or arbitrary-depth renormalization group closure.

## Independently checked calculations

1. **Gaussian moment and orthants.** Direct inspection of
   `YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/Many.lean`, particularly `shading`,
   `orthant` and `rectangle`, confirms

   \[
   \operatorname{sweep}(A)
   \{z:\forall i\in X,\ t\leq|z(i)|\}
   \leq2^{|X|}\exp\left[\left(-st+\frac{Ms^2}{2}\right)|X|\right]
   \]

   for positive semidefinite covariance and the stated quadratic-form bound.
   The derivation uses the covariance of one linear functional. It does not
   require independent coordinates. The empty set gives equality with one.

2. **Shared witness coordinates.** Direct inspection of `Crash.lean`,
   `count_for` and `shattered`, confirms both counts

   \[
   |U(F)|\leq|X|\leq|U(F)|\operatorname{ballCost}(D)m
   \]

   and the witness-choice bound
   \((\operatorname{ballCost}(D)p)^{|X|}\). The two nonnegative differences
   displayed in the reviewed note prove the exponent bound exactly. With
   \(M/2+H\operatorname{ballCost}(D)m\leq t\), the resulting price is

   \[
   [2\operatorname{ballCost}(D)p e^{-H}]^{|X|}.
   \]

   The exponent counts warning addresses, while the Gaussian inequality is
   applied to distinct witness coordinates. This distinction is retained.

3. **Actual covariance.** `PressureC.lean`, `Allow.mate`, and `Control.lean`,
   `top`, give the bound for `X.shutter.frameMean X.plate` with the actual
   `payE` constant. `Resolvent.lean` gives

   \[
   \operatorname{payE}(\eta,r,Q,m)
   =\operatorname{price0}\bigl(\operatorname{band}(\eta,r,Q)
                 -2\operatorname{retain}(\eta,r,Q)\bigr)
     m\operatorname{payInv}(r).
   \]

   `Allow.weather` makes the summation exponent positive. The note correctly
   distinguishes this window covariance from the complete inverse matrix;
   `Allow.drift` is the separate comparison estimate.

4. **Physical threshold and all warning species.** `ResponsePrice.lean`,
   `warning_count`, `charge_area` and `alarm_bills`, together with
   `Census.width_bound`, give exactly

   \[
   u=4(L.\mathrm{val})^4|G.\mathrm{ColorIndex}|,
   \qquad W=11(L.\mathrm{val})^4+9,
   \]

   \[
   V(x)\leq625\operatorname{Delay.bill}(G,L,x)^4,
   \qquad E(x)=2V(x)u e^{-\varepsilon H(x)},
   \qquad\varepsilon=\xi/4.
   \]

   The source's weaker coupling-band estimate is indeed
   \(X.t\operatorname{gStep}(R.\beta)^{-1}\geq p(x)/2\).
   The purchased inequalities imply

   \[
   M/2+\varepsilon H(x)V(x)W
   \leq2\varepsilon p(x)
   =\xi p(x)/2.
   \]

   Thus the constant `8` in the fully expanded single-warning price and the
   count `11(L.val)^4+9` are correct. The formula is used in the admitted
   positive-coupling regime stated by the author.

5. **Full physical integration.** Direct inspection of `Weaving.lean`,
   `every`, `lease`, `integrated`, `combined` and `statements`, confirms that
   the entire molecule is integrated over
   `F.Slice G × Air f G`. Its support lies in one joint catastrophe event.
   Only after bounding that one event does the price become the product
   of `H.text` factors. The normalized Haar factor does not introduce an
   extra volume or probability constant.

6. **Supplying the abstract closure.** `Threshold.lean`, `Fire.lean` and
   `IssuePlan.lean` agree with the stated actual-input chain:
   `Cash.goods`/`gross` and `Target.certify` supply `Cash.anew`, while
   `Target.quotesTogether` obtains the same physical `Cash` from
   `Target.issue`. The numerical `Ready` condition is not assumed anew
   at the final physical application.

## Quantifier and evidence boundaries

The formula selected for `E` is independent of the requested `Rate` exponent;
the eventual threshold may depend on that exponent. The proof chooses that
threshold before the torus sizes, configurations and warning set. It does not
choose one finite threshold that works for every exponent at once.

The note correctly leaves the deeper stationary/coercive inputs, the complete
packet grant, inherited and logarithmic physical estimates, and the complete
`Cash.charged` construction as explicit source suppliers. The actual schedule
and coupling-band requirements remain part of the physical statement.

This review checked the analytic bridge and its local source interfaces. The
author's finite overlap enumeration and file-hash receipts are separate evidence;
they are not used here as proofs of infinite sums or continuum limits.
