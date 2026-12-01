# X2 original folded Wronskian: exact spin/energy disintegration and a scale obstruction

Inputs: original Wilson–Majorana folded source algebra, pinned [full-spinor formula](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/9942eea8a4cdf52620a997b54ae41ccb4e47ddd1/n1/research/cliff40_20261126/15/b08_bv_current_bridge_20261201/signed/full_spinor_endpoint_margin.md) eqs. (2)–(3), and [complete thermal Gram](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/9942eea8a4cdf52620a997b54ae41ccb4e47ddd1/n1/research/cliff40_20261126/15/b08_bv_exchange_20261201/conditional/complete_thermal_gram_remainder.md) §§1–2. Preserve the actual positive physical transfer, AP ordinary trace, full four-spinor source, all common spatial momenta and both arcs. This is an exact audit of a denominator gate, not a new sign claim.

Let \(t=N/3\), \(E=\log(\lambda_r/\lambda_s)>0\) on ordered positive-eigenvalue pairs, \(h=(N/2-t)E=tE/2\), and \(X=\langle r|T_\chi|s\rangle\). Denote \(D=\partial_0^c\). The complete ordinary folded weights
\[
w_{rs}=\frac{2(\lambda_r\lambda_s)^{(N-4)/2}\cosh h}{N^3 Z_N}
\]
give \(c_2=\sum w_{rs}\|X\|^2\), retaining all ordered equal-gap weights with their actual, non-duplicated multiplicities. Define the actual probability \(\mu\) by dividing these weights including the full \(\|X\|^2\) by \(c_2>0\). Set \(f=\sinh E\), \(s=\tanh h\) and \(u=X^\dagger\gamma_0X/\|X\|^2\) on nonzero source weights. At equal gaps put \(f=s=0\); their ordinary weights remain in the probability. Source-zero entries need no \(u\). In the original unfolding, the gamma-odd arc has factor \(-\sinh h\); the centered difference has \(D[-\sinh h]=+\sinh E\cosh h\), agreeing with the pinned gamma-zero spectral convention. This assumes no sign of \(Dc_1\). Consequently
\[
-c_1/c_2=\langle s u\rangle_\mu,\quad -D c_2/c_2=\langle f s\rangle_\mu,
\quad D c_1/c_2=\langle f u\rangle_\mu.
\]
Thus for \(W=c_2(-D c_2)+c_1D c_1\),
\[
\frac{W}{c_2^2}=\operatorname{Cov}_\mu(f,s)+\langle f\rangle_\mu\langle s\rangle_\mu(1-u_fu_s),
\quad u_f=\langle fu\rangle/\langle f\rangle,\quad u_s=\langle su\rangle/\langle s\rangle.
\]
The means of (f,s) are nonzero if (-Dc_2>0); absolute convergence of (langle f
angle) follows from the admitted neighboring moments. Covariance is nonnegative by the two independent copies identity and monotonicity. Each signed spin mean is in ([-1,1]). Both summands are actual full-source scalars. For ordered separated bags (I<J) of energy weights (p,q), their explicit contribution to the covariance is at least (pqinf_{I,J}(f_J-f_I)inf_{I,J}(s_J-s_I)). A margin (|u_f|le1-eta) or (|u_s|le1-eta) gives at least (etalangle f
anglelangle s
angle) from the second term. Equal-gap ordinary weight can contribute through the positive covariance, not via a fictitious continuous (coth) extension.

## Abstract obstruction and exact audited condition number

At one positive gap (E=log2), use a complete spinor with two nonzero gamma-zero projections of squared amplitudes proportional to ((1+u)/2,(1-u)/2); keep both reflected thermal orientations. This is an abstract positive transfer algebra test, not a Wilson field, Hamiltonian, or signed Haar counterexample. One may use a two-state ordinary positive transfer (T=mathrm{diag}(1,1/2)) for the pair weights, with opposite parities and common momentum, and encode the original sign rule in the reversed arc. Any separate E/B derivative Gram strictness can be met, for example, by choosing the electric column collinear with the plus spin component and the magnetic column the minus component. At each finite cutoff there are nonzero positive weights in both spins. Let (y=2^t), (s=(y-1)/(y+1)), (f=3/4), (u=1-y^{-2}). Then (g/c_2=f s\asymp1) for (g=-Dc_2), but (W/c_2^2=f s(1-u^2)\asymp 2^{-2t}). No uniform size for the unnormalized current is asserted.

With (C_pm=(c_2mp c_1)/2), (b_pm=D C_pm/C_pm), the values in the same example are
\[
 b_\sigma=-f\frac{s+\sigma u}{1+\sigma su},\qquad
 \kappa_{\rm arc}=\frac{|b_+|+|b_-|}{|b_++b_-|}
 =\frac{u(1-s^2)}{s(1-u^2)}\asymp 2^t.
\]
Both directions are essential: one slope tends to (-f) and one to (+f). This demonstrates why a per-channel absolute-action covariance estimate or an ordinary current bound does not by itself supply the W-relative normalization. The unrestricted near-pure-spin limit also has a nearly vanishing (Gamma)-opposite current norm; this is not a claim that actual Wilson spectral measures behave this way.

If the actual mixed responses at a fixed mass are (r_pm=DQ_pm/C_pm) for the unchanged electric/current cross row, the exact projection is (F_{
m aux}=-2(b_+r_--b_-r_+)/(b_++b_-)). If both physical (b_pmle0), the bound becomes (|F_{
m aux}|le2max|r_pm|), with no minority normalization loss in this final expression. Otherwise the abstract (kappa_{
m arc}) can be unbounded. Control of (Q_pm) or their mass/gauge responses relative to the actual (C_pm) is separate; (widehatdelta) regularity also remains distinct.

## Actionable cut-scale target

At macroscopic (t), two separated fixed positive energy bands have (s) almost equal to 1, so an energy-spread lower estimate alone may be exponentially weak. A verified actual minority-spin lower weight of both full current components in the (f)-weighted thermal derivative norm would provide a direct W floor at the actual (g,c_2) scale. The existing bounded collar/Casimir moments are upper estimates, not such a lower spin margin. The actual plus-channel low-gap mixed heat weight at fixed positive mass and short lag cannot simply be moved to the signed mass and (t=N/3); it needs both a matched negative-mass trajectory and control of the transfer-reweighted weight relative to the complete (c_2) or its derivative. The #239 positive endpoint half-channel derivative condition (9) is source-specific, almost the direct needed bypass, but not established at a signed near-critical mass. A raw gauge plaquette energy moment has no information about (u_f,u_s) without a state/source comparison. More quantitatively, in the biased probability with density \(f/\langle f\rangle\) relative to \(\mu\), if the weight of \(E<a/t\) is at most \(\epsilon\) and \(|u_f|\le(1-\epsilon)\tanh(a/2)\), then \(|Dc_1|\le -Dc_2\), and both half-channel derivatives have the appropriate monotonicity. This is a falsifiable target on the actual negative-mass source spectrum, not a proved bound. No score change.
