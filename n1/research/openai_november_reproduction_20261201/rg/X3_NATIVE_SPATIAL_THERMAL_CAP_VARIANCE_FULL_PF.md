# Native one-slice spatial mass readout self-averages under the actual thermal-cap Pfaffian

Wilson–Majorana, original negative Gaussian orientation and AP seam. The static exterior is the genuinely nonflat matched two-axis profile with \(U_1=e^{\theta T_1}, U_2=e^{\theta T_2}, U_3=e^{\varphi T_3}, U_4=I\), \(1-\cos\theta=b/\beta,\ \varphi=2\pi/N,\ m=-b/\beta+\mu/N\), \(\beta=4\log N\), \(b>0\), \(|\mu|\le M_0\), even \(3\mid N\). Keep all other links frozen; choose \(k\) active spatial links of direction 1 or 2 on one fixed slice, no two incident in the same Wilson plaquette. Up to \(cN^3\) such private links can be chosen by bounded-incidence packing. Integrate each over the **full** SU(2) exponential ball \(U_e=U_e^0\exp(\beta^{-1/2}X_e)\), \(|X_e|\le R\), with fixed \(R>0\). Retain the genuine original Wilson conditional density and complete physical Pfaffian, without dividing by unweighted Haar or omitting any Majorana mode. This is a positive actual conditional law, not an ambient typicality statement.

## 1. Positivity and uniform conditional Hessians, even with \(k\) growing

For the original static exterior, the one-particle positive recurrence from X3_NATIVE_LOG_POLE_NONFLAT_THERMAL_WIDTH_AP_SHELL.md gives a volume-independent operator bound \(C\) on the full spatial slice-to-slice blocks of the AP \(G_0=D_0^{-1}\), irrespective of its \(O(N)\) full inverse norm. Every changed spatial hop has endpoints in the same marked slice \(E\); bounded nearest-neighbor degree yields \(\|V\|=\|D_U-D_0\|\le C_R/\sqrt\beta\) uniformly in \(k\). Hence \(I+G_{0,EE}V_{EE}\) is invertible with norm-controlled inverse at most 2 eventually. The same holds along the product-cap geodesics from the static exterior. The oriented physical Pfaffian \(p(U)\), positive at the static AP exterior, therefore stays positive on the **entire** cap; no replacement by its absolute value is used. The exact original block \(G_{EE}\) stays uniformly bounded after inclusion of all active links.

Write \(\ell=\log p\) on this cap. For scaled exponential coordinate \(X_{e,a}\), \(D_e=\partial_{e,a}D\) has support at the two original endpoints \(E_e\), fixed rank and \(\|D_e\|\le C/\sqrt\beta\); the same-link second derivative is \(O(\beta^{-1})\), and a mixed different-link derivative of \(D\) is zero. Thus
\[
 \partial_e\ell=\tfrac12\operatorname{Tr}(GD_e),\qquad
 \partial_f\partial_e\ell
   =\tfrac12\operatorname{Tr}(G D_{ef}-G D_f G D_e).
\]
In particular \(|\partial_e\ell|\le C/\sqrt\beta\) for every cap point. For a fixed row of its Hessian, sum mixed absolute terms using
\[
 |\operatorname{Tr} G D_f G D_e|
 \le C\beta^{-1}\|G_{E_e,E_f}\|_2\|G_{E_f,E_e}\|_2.
\]
The sum over \(f\) is \(O(\beta^{-1})\) by Cauchy–Schwarz over \(f\): both squares sum to \(O(1)\) since rank \(E_e\) is bounded, all \(E_f\subset E\) have bounded endpoint multiplicity, and both operator sides of \(G_{EE}\) are bounded. The local second derivative is of the same size. This proves a **pointwise Hessian matrix norm** bound \(C/\beta\) on the whole cap. It does not exchange a supremum over fields with the row sum, and does not claim a Dobrushin influence bound of that stronger shape.

After freezing the exterior all Wilson factors are per-link exponentials because the chosen links share no plaquette. Their actual measured relative staples at the static baseline satisfy \(h_{e,0}=6+O(\beta^{-2})\), \(|h_{e,\perp}|\le C/\beta\): each contributing relative staple equals a static plaquette loop up to conjugation or inversion; noncentral spatial commutators are \(O(\theta^2+\theta\varphi)=O(\beta^{-1})\), and temporal plaquettes are trivial. With \(X_e=\sum x_aT_a\), the actual fundamental quaternion in the centered chart is \((\cos(|x|/(2\sqrt\beta)),\hat x\sin(|x|/(2\sqrt\beta)))\). Therefore the negative scaled Wilson log-density \(-\beta h_e\cdot q(X_e)\) has Hessian \(h_{e,0} I/4+O_R(\beta^{-1})\) on each fixed scaled ball; its transverse linear term is \(O(\beta^{-1/2})\). The fundamental Haar Jacobian \(\propto(\sin(|x|/(2\sqrt\beta))/(|x|/(2\sqrt\beta)))^2\) adds a Hessian \(O_R(\beta^{-1})\) and no boundary sign. Combining with the original Pf term above, the full physical negative log-density \(U(X)\) has \(cI\preceq \nabla^2U\preceq CI\) independently of \(k,N\) for large \(N\), on the convex Cartesian product of balls. The single-link conditional densities have uniformly bounded oscillation and asymptotically even radial leading law, even after conditioning the other \(k-1\) angles: the Wilson/Haar factors give it directly, and the true Pf log varies by at most \(C/\sqrt\beta\) on one fixed scaled ball by the derivative bound.

## 2. Exact projected mass readout and matching conditional variance bounds

Let \(P\) span the two conjugately paired normalized plane-wave spin-color extremal states (both retained \(\gamma_4\) spins) on that spatial slice, with \(p_3=\pm\varphi\) and color \(w_\pm=(e_1\pm ie_2)/\sqrt2\), and respective \(\gamma_1\gamma_2=\pm i\). For an actual varied \(R_e=\operatorname{Ad}U_e\) let \(R_e^0\) be its static value. The exact restricted perturbation is the scalar
\[
 PVP=F(X)P,\qquad
 F=\frac1{N^3}\sum_{e\ {\rm active}} f_e,\qquad
 f_e=-\Re\, w_+^\dagger (R_e-R_e^0)w_+ .
\tag{1}
\]
Indeed each direction 1,2 hop connects the same z so the plane phases agree for its two orientations; spatial real Wilson part gives the color symmetric form and preserves spin eigenspaces. The kinetic part has zero planar spin diagonal (\(\gamma_1,\gamma_2\) flip \(\gamma_1\gamma_2\)); its color offdiagonal also vanishes exactly, since \(w_+^\dagger M w_-=w_-^T M w_-=0\) for every skew \(M=R_e-R_e^T\). This reasoning allows arbitrary actual SU(2) cap variations, not merely one-axis commuting perturbations. The exact identity \(1-\Re w^\dagger R w=\frac12\|(R-I)w\|^2\) shows \(|f_e|,\ |\nabla f_e|\le C/\beta\) on the scaled ball because \(R_e-I=O(\beta^{-1/2})\). At its center the derivative in the rotated link's own axis is \(\sin\theta/(2\sqrt\beta)\asymp_b \beta^{-1}\), and remains positive of that size on a sufficiently small fixed interior ball by the \(C/\beta\) bound for its second derivatives.

Under the full positive conditional law above, Brascamp–Lieb/Poincaré on the convex product support gives
\[
 \operatorname{Var}_{\rm actual}(F)\le C\sum_e\mathbb E|\nabla_e F|^2
 \le C k/(\beta^2 N^6).
\tag{2}
\]
The convex-domain form can be obtained from the usual strongly log-concave inequality by convex smooth barriers; it is not asserted for a signed Pfaffian law. A matching lower follows without approximating the full law by independent links. Choose a nonnegative smooth fixed bump in the interior ball where \(\partial_{e,j} f_e\ge c/\beta\), and let \(v_e\) be that bump times the unit vector in direction \(j\) for each active link. The exact one-link conditional density bounds from section 1 give \(\mathbb E v_e\cdot\nabla_e f_e\ge c/\beta\). With \(v=(v_e)\) set \(W=\nabla\cdot v-v\cdot\nabla U\); boundary terms vanish since the appropriate bump is supported away from each normal boundary face. Exact integration by parts yields \(E W=0\), \(E[(F-EF)W]=-E[v\cdot\nabla F]\), and
\[
 E W^2 = E\big[\operatorname{tr}((\nabla v)^2)+v^T(\nabla^2U)v\big]\le Ck.
\]
For the last identity differentiate \(W\) and integrate \(-v\cdot\nabla(\nabla\cdot v)\) by parts once; the terms with \(\nabla U\cdot(\nabla v)v\) cancel. Thus Cauchy–Schwarz gives
\[
 c k/(\beta^2 N^6)\le\operatorname{Var}_{\rm actual}(F)\le C k/(\beta^2 N^6).
\tag{3}
\]
In particular the rescaled spatial sample mean \((N^3/k)F\) has standard deviation comparable to \(1/(\beta\sqrt k)\) with the **full original same-cap Pfaffian**, not just with Haar or with Wilson-only weights. At \(k\gtrsim N/\beta^2\) the diagnostic pressure variance scale \(N\operatorname{Var}\) is bounded; producing a pointwise mass error \(O(N^{-1})\) from a single concentration estimate instead needs \(k\gtrsim N^2/\beta^2\). These are two different requirements, and (3) by itself proves neither a pressure transfer nor matching the full mass.

There is also a nonzero projected **mean** shift in this actual cap. On the uniformly asymptotically even conditional law, the linear term of \(f_e\) has expectation \(O(\beta^{-3/2})\). Expanding \(\frac12\|(R_e-I)w\|^2\) about \(R_e^0\), the quadratic leading term is \( (2\beta)^{-1}\|L_{X_e}w\|^2\) with all remaining terms uniform \(O(\beta^{-3/2})\). The leading radial law on the fixed ball has positive expectation of that square, so \(E f_e\asymp \beta^{-1}\) with positive sign. Thus spatial averaging decreases statistical noise but does not remove the deterministic first projected drift. Its subtraction would require physically tracking the appropriate same-history coefficient, not centering the reference away silently.

## 3. Same-cut quantitative leakage for the original separated row; limitation

Keep the two marked original-current stencils disjoint from this active slice, at a fixed physical AP separation. Their matching static plane-wave curvature-gluino row from X3_NATIVE_LOG_POLE_NONFLAT_THERMAL_WIDTH_AP_SHELL.md has spatial norm \(\alpha\) (choose either original clover component or its exactly matched decorated probe). Its full static propagation to \(E\) lies in the same protected Fourier channel with per-site size at most \(C\alpha N^{-3/2}\). Only \(O(k)\) endpoint sites matter, so both unnormalized AP source-to-\(E\) row norms are at most \(C\alpha\sqrt{k/N^3}\). In the exact native resolvent correction there, the **first** term uses (1) and costs \(C\alpha^2 k/(\beta N^3)\), not merely \(C\alpha^2k/(\sqrt\beta N^3)\). Each higher-order part is controlled together by
\[
 \|V_{EE}G_{0,EE}V_{EE}(I+G_{0,EE}V_{EE})^{-1}\|\le C/\beta .
\]
Hence the complete ordered current variation for this one genuine active slice is bounded by \(C\alpha^2 k/(\beta N^3)\) at the original AP clock, uniformly on the full thermal-width cap and thus after its actual Pfaffian-weighted Haar average. The higher-order spin/color/other-momentum leakage is of the **same** scale as the first projected mass drift, not smaller just because its empirical mean concentrates. This is why (3) is not a variance statement about the full physical Schur mass. It gives no long-history product estimate when O(N) time slices can interact through near-pole soft neighbors, nor any estimate of the probability of the frozen nonflat exterior. See the companion exact static spatial texture for the systematic mass shift which survives averaging.


### A cutoff-dependent, native concentration bound

For the sample mean \(\bar f=k^{-1}\sum_e f_e\), pointwise \(\|\nabla^2\bar f\|\le C/(\beta k)\) because it is a sum of single-link functions. Thus the *same physical conditional law* further tilted by \(e^{s\bar f}\) stays uniformly strongly log-concave for \(|s|\le c_1\beta k\). Its \(\operatorname{Var}_s(\bar f)\le C/(\beta^2k)\) by the same Brascamp–Lieb inequality. Integrate this second derivative of the log moment generating function and optimize Chernoff: for \(0<x\le c_2/\beta\),
\[
 \Pr_{\rm actual}(|\bar f-E\bar f|\ge x)\le 2e^{-c_3\beta^2 k x^2}.
\]
No nearby-mass determinant estimate or independence under the interacting conditional enters. This gives \(N^{-1}\)-resolution only once \(k\beta^2/N^2\) is large; it does not reduce the systematic \(O(\beta^{-2})\) spatial Schur drift in the companion example.

Companion standalone `/agent_notes/lattice/odd0242/verify_X3_native_spatial_thermal_variance_and_Schur.py` passed 158 exact checks: genuine noncommuting rational SO(3) thermal-cap projection algebra, the alternating spatial clover, exact hard-neighbor AP poles (up to N=36), correct periodic soft zero/product wave, exact hard spin/color anisotropic singular and mass formulas, and the Stein score identities under exact correlated Gaussian polynomial integration. The full original Pfaffian Hessian and convex-cap variance bounds are analytic, not inferred from a surrogate sampled measure.
