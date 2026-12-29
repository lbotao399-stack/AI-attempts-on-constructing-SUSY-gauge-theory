# Ordinary longitudinal Maxwell source: exact common-scale Ward extension test

This is a direct ordinary prescription check of the complete held-source gradient Ward. It exposes a finite mismatch if one naively evaluates the unpaired nonlocal Maxwell longitudinal term by the common Schwinger representation of the high graphs, instead of using its exact source Ward and compensating external rotations. It is not a physical source difference.

Use the prior ordinary normalized Gaussian f, same four current spectator assignments, actual spin b=-2dir, and both complete held gauge and spin symbols (including the proper background gauge-fix). The ordinary P connector contribution to either of the localized gradient Taylor profiles below vanishes as before: its projected local first-gradient jets are the same lower polynomial with its true higher derivative terms absent at the target orders. Reindex the translation term with a genuine common translation at the continuum integral level, not the finite AP analytic jet.

## 1. Compact polynomial-gradient comparison and exact Maxwell H0 factor

For H_poly(x)=\(2 f(x)(dir_e\cdot x)^{e+1}/(e+1)!\), normalized to the bare gradient convention \(B^{\rm grad}=-\partial H\), the Fourier scalar factor is
\[
2 i^{e+1}(-2)^{e+1}(dir_e\cdot\ell)^{e+1}\hat f/(e+1)!.
\]
High background insertion is \(-i\ell_\mu H\); independently, use prior exact full Ward to replace by lower external rotations (translation is a true exact k shift for the continuous common representation). The lower spectator rotation integrates to zero: H harmonic derivative degree e+1, while the literal spectator has at most one derivative; the only possible e=0 remaining f targets are f1/f2, and for f1 the derivative coefficient is constant; null repeated ℓ factors otherwise give zero by radial angular moments. Remaining responding rotation is the original lower \(E(k;q+\ell,t)\) with coefficient \(-c_{XY}\); no high D2/cubic input.

The actual nonlocal longitudinal term from ordinary linear Maxwell current \(H_0=-4s\int(\partial_b f)\gamma_b X G_0\), in units of the same \(-4s\) local current factor and the above \(-\partial H\) convention, has scalar Fourier \(2i(dir_e\cdot\ell) \hat X_f/\ell^2\). Indeed \(b=-2dir_e\) and \(dir_e\cdot\partial (dir_e\cdot x)^e=0\) give \((\partial f)\cdot b\,X_e=-2\partial_{dir_e}(f X_e)\); use actual Maxwell \(\Delta G=-\delta\) and prior sign. Thus the **genuine longitudinal Maxwell H0** differs from the polynomial-gradient scalar factor by the precise ratio
\[
-\frac{e+1}{2\ell^2}.
\]
This contributes an extra radial division and constant, not an independent local amplitude.

## 2. Exact common λ evaluation versus Ward-reduced representation

The two supplied symbolic drivers use the same common total-Schwinger Gaussian moments as the previous ordinary held-force calculation. In high form use direct full gauge+spin symbols with b replaced by ℓ and the actual scalar factor \(-iH\). In lower form use only the ordinary mixed one-response symbol and the exact exterior rotation coefficient \(-c_{XY}\), all actual P derivative/color factors. Translation under the true common k shift has zero integrated contribution; it is not discarded from an analytic finite mesh. For actual Maxwell H0 the extra 1/ℓ² multiplies the Gaussian moment of total ℓ degree J by \(B/(1+J/2)\), \(B=1+\lambda\theta(1-\theta)\): normalized radial moment ratio follows from Γ(1+J/2)/Γ(2+J/2). This decreases the B exponent by one and carries the exact \(-(e+1)/2\).

For the polynomial-gradient test:
- high common λ integrated UV coefficient sum0, soft pole0; exact UV finite +11/108, other finite −11/108 ⇒ total0.
- Ward lower-only: UV0, soft0; exact finite +7/108−7/108=0.
Thus the two independent ordinary prescriptions genuinely agree on this test.

For the **nonlocal H0** longitudinal Maxwell:
- high direct common λ UV logarithmic coefficient \(1/72\), soft pole0, finite UV −119/3240 plus positive-alpha \(503/12960\) ⇒ finite \(1/480\) in stripped \(1/(16\pi^2)\) units;
- exact Ward lower-only same UV \(1/72\), soft0, finite UV −11/432 plus \(7/432\) ⇒ finite \(-1/108\).
Their finite difference (high minus lower) is exactly \(49/4320\), not zero. Both have the same UV subtraction log normalization for this comparison. This finite discrepancy is an explicit ordinary illustration that changing rational representations before imposing a common λ cutoff can carry a source-contact Ward correction (e.g. canceling a denominator is an integration by parts in the Schwinger parameters and differentiates the cutoff). It is not an allowed free finite adjustment after seeing Q1P: the **exact source Ward with its actual lower rotation** is the independent reference for this pure-gradient sector. A covariance-preserving ordinary longitudinal extension must include the true compensating external-source rotation and its proper finite source response. Simply evaluating the high unpaired H0 term in the auxiliary common λ cutoff and claiming gauge cancellation would give a wrong finite answer.

The previous common-force spectator + responding-square cancellation treats H0 by the exact complete gradient Ward (hence not by the naive unpaired high H0 integral). This test shows why that order matters, and makes the specific actual source/contact extension visible. It still does NOT prove that the complete original selected physical marked source uses this extension or that the full ordinary finite scheme is gauge covariant in every channel. True high source and proper/current/normalizer matching remain. No physical qP/Q2 value or score.


## 3. Radial compact-profile extension of this explicit Ward defect

The Gaussian factor ratio \(-(e+1)/(2\ell^2)\) in §1 used \(W^{(e+1)}=-W^{(e)}\). For a general smooth radial normalized Fourier weight \(W(L),L=\ell^2\), keep the true two scalar factors instead of asserting that ratio: polynomial \(H_{\rm poly}\) is \(2(2i)^{e+1}(dir_e\cdot\ell)^{e+1}W^{(e+1)}(L)/(e+1)!\), whereas true Maxwell H0 in the same normalized \(-\partial H\) convention is \(2i(2i)^e(dir_e\cdot\ell)^{e+1}W^{(e)}(L)/(e!L)\). The latter follows from the exact null polynomial \(\partial_{dir}(dir\cdot x)^e=0\); it is not an assumed common regulator vertex.

In the exact moment calculation the former has radial derivative index e+1; the latter's division by L reduces the effective Gaussian radial β by one and uses derivative index e, exactly as in the H0 checker. Apply the radial profile lemma with \(w_r(L)=(-1)^r L^{r+1}W^{(r)}(L)/(r+1)!\). Its logarithmic moment differs from its Gaussian value by the same \(\Delta m=\int LW\log L-(1-\gamma)\) for every r. The polynomial-gradient high and lower calculations each have total UV coefficient0 and soft residue0, hence their exact finite zero is unchanged. The H0 direct high and lower Ward calculations each have **the same** total UV log \(1/72\) and no soft residue, so each finite part shifts by the identical \(-\Delta m/72\); their difference \(49/4320\) is unchanged. This is a true profile-independence statement about the common-scale **Ward extension defect**, not a profile-independent physical anomaly. A genuine gauge-covariant physical scheme must still use the exact lower/source Ward extension for the longitudinal H0 term, rather than interpret the common-parameter high-minus-lower defect as a quantum qP correction.
