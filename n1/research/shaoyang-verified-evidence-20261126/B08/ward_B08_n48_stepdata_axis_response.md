# N48: positive exact first coarse gauge body and an actual StepData axis bound

This is the original thermal N48 Wilson–Majorana **bare input** with no additional effective factor R. The first fermion integration is [#167 Eqs. (29), (36)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/9ce8a0d8426c15488b61b60059a7ffa06b4021a0/n1/research/cliff40_20261126/14/ward_period/ward_period_conditioning.md#L512-L632), and the gauge blocking uses the actual full tagged kernel formula of [a9013875 Eqs. (3)–(4)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/a901387556ac578738baa8c5e0c5360bcc865656/n1/research/october_route_20261125/w5_soul_step/conditional_measure/body_gauge/normalized_conditional_gauge_derivatives.md#L45-L85) with the real coarse axis of [#156 Eqs. (22)–(24)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/99659dfc3f2bd752fd64dc763bc05c4aa2155a59/n1/research/cliff40_20261126/10/README.md#L415-L459). The result holds for **any actual StepData instance with that formula** on this input, with its retained penalty and tag weights; it does not construct a matching calendar/admission instance. It is not about the result of integrating the coarse Grassmann variable, which could again be a signed marginal.

## The exact Schur scalar is positive on all compact fine fields

Use charge compatibility and real oriented Majorana coefficients as in those pins. The scalar after setting all coarse Grassmann generators and external sources to zero is

$$
 P_L(U,m)=3^{-6V_c}\operatorname{Pf}(CL(U,m))/\operatorname{Pf}(C),
 \quad L=D_W(U,m)+Q(U)^\dagger Q(U).
$$

The real oriented Pfaffian ratio is nonzero on the physical mass cap by the all-compact accretive bound `Re L ≥ I/2592`. At each fixed U increase m to any positive value m0. The real Hermitian part only increases; the allowed charge-skew matrix and real ratio stay nonzero all along this path. Next at m0 interpolate L to m0 I using (m_0I+s(D_W(U,0)+Q^\dagger Q)), (s\in[0,1]); the massless Hermitian part is positive semidefinite by the Wilson hopping form, so this path also stays nonzero. At m0 I the ratio is exactly (m_0^{6V}>0). Hence (P_L>0) on the whole original mass cap, not merely with high probability. The same gap and unitary C give the optional explicit floor (P_L\ge3^{-6V_c}2592^{-6V}) from the product of singular values and (|\operatorname{Pf}C|=1). This orientation proof is **for the fixed-fine Schur scalar**, not a claim that the original physical Pfaffian has this sign after integrating coarse χ.

Let (w=e^{-\beta S_g}P_L), (k=\beta\,\mathrm{penalty}) in the actual StepData. For a coarse field V the actual zero-source/zero-coarse-Grassmann body is therefore
$$
 Z(V)=\int w(U)\sum_t \ell(U,t)K_t(V\mid U)dU>0 ,
$$
with the intact normalizers in (K_t), (ell\ge0) summing to one, and no cut in U. If (C_k>0) is the product noise normalizer from the source and (M_c=4V_c) coarse bonds, an explicit finite floor for the whole compact coarse lattice is (Z(V)\ge C_ke^{-2kM_c}3^{-6V_c}2592^{-6V} Z_{\rm gauge}(\beta)). This keeps the actual pure gauge integral, not 1. The source labels and all normalizers are fixed, and the standard signed endpoint/body split in #157 cannot cancel Z(V) as a global scalar.

## Adjacent coarse controls in the original normalization

For actual coarse fields V,W that differ only on a set B of bonds, the original source ratio at **each** unchanged fine/tag coordinate is
$$
 \log(K_t(W\mid U)/K_t(V\mid U))
  =k\sum_{b\in B}\operatorname{Re}\operatorname{tr}_{2}[(W_b-V_b)Q_b(U,t)^{-1}]/2 .
$$
The Q in this formula is the source's tagged **gauge prediction** and not the fermion Q in L. Exact positivity then transports the pointwise interval through the entire integral:
$$
 |\log Z(W)-\log Z(V)|\le k\sum_{b\in B}\|W_b-V_b\|_{\rm op}.
$$
There is no factor counting unchanged bonds, extensive scalar, signed denominator penalty, or finite-difference truncation. At V=I and one center flip the original coarse action (S_g) changes by 12, so a putative **exact pure Wilson body** (Z=Ae^{-\beta_0 S_g}) must have (|\beta_0|\le \beta\,\mathrm{penalty}/6). This is a necessary source-native bound, not existence of such a representation. If a fixed remainder Rg is admitted, the same bound applies to the actual contrast (12\beta_0+Rg(W)-Rg(I)), not to `beta_0` alone.

For a unit-norm coarse axis (V_b(s)=e^{sA}V_b), (A^2=-I), write (X=\Re\operatorname{tr}(V_bQ_b^{-1})/2), (Y=\Re\operatorname{tr}(AV_bQ_b^{-1})/2), and let (E_V) refer to the **positive** original restored (w\ell K/Z(V)) with the Schur scalar included. The genuine first and second log jets are
$$
 \partial_s\log Z=kE_VY,qquad
 -\partial_s^2\log Z=k E_V X-k^2\operatorname{Var}_V(Y).
$$
The formula is on an actual real coarse axis; no complex division is used. At identity, the pure Wilson single-link Hessian of (S_g) is 6, so if exact pure Wilson body were independently proved, these jets would give (6\beta_0=k E_I X-k^2\operatorname{Var}_I(Y)\le k). The connected variance term is essential; positivity of Z/transfer does not determine its dominance, even if (E_IY=0). Two distinct coarse bonds have no direct mixed log-kernel contact by #156, but (partial_s\partial_t\log Z=k^2\operatorname{Cov}_V(Y_b,Y_{b'})) survives. For two perpendicular outgoing links of one plaquette at V=I marked along the same unit axis, the coarse Wilson action mixed Hessian is (-1); the pure Wilson log body would then give (+\beta_0) here. Thus the same-bond and two-bond tests give two actual estimands with a required equality if the exact pure Wilson normalization is used. Neither test by itself defines the source's coupling convention with a remainder.

**Acceptance boundary.** This proves positivity and finite comparison on the first actual gauge-body integrand whenever the pinned StepData kernel is used, and identifies favorable/necessary statistics on that law. It does not validate an N48 admission, match the actual reference class of #157, give an outward signed positive lower bound for the projected coupling, or evaluate its two bare-coupling faces. The shortest next evidence is a named admitted StepData instance on the coupled mass box and an identified gauge projection, then outward enclosures for (E X), variance/mixed covariance (or direct log contrasts) on both faces with the projected remainder. No arbitrary or synthetic cutoffs are used here.
