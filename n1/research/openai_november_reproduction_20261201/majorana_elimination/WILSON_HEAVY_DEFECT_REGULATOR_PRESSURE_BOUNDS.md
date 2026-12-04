# Actual heavy defect-only regulator pressure and rare-count bound

Work at \(m=-1/2,\ \beta=4\log N,\ V=N^4\), with original physical AP seam, all original gauge fields, \(Z>0\) the oriented signed Wilson–Majorana partition. Use the exact scalar endpoint \(P_{\rm bad}\) from [defect-only reduction](WILSON_HEAVY_DEFECT_ONLY_BORDERED_ENDPOINT.md): a site qualifies when its radius-six maximum adjoint plaquette chord exceeds \(1/240\). Let \(v_\theta=|\operatorname{Pf}(C\gamma_5(H+i\theta P_{\rm bad}))/\operatorname{Pf}C|\), \(Z_\theta=\int e^{-\beta E}v_\theta\,dU\), \(R_\theta=Z_\theta/Z\). Put \(S_{\rm bad}=\operatorname{supp}P_{\rm bad}\).

**Claims.** For constants independent of cutoff and \(\theta\in(0,1]\), sufficiently large admitted \(N\),
\[
 1\le R_\theta\le\exp[C V(\beta^{-1/5}+N^{-1})],\qquad
 0\le\log(R_{c\theta}/R_\theta)\le C V\beta^{-2}\log c
 \quad (1<c,\ c\theta\le1).
\]
Moreover for every fixed \(B>0\) there is \(K_B\) independent of cutoff and regulator such that
\[
 \frac1Z\int_{\{|S_{\rm bad}|>K_B V\beta^{-6/5}\}}
            e^{-\beta E}v_\theta\,dU\le e^{-BV\beta^{-1/5}} .
\]
The second claim is an *actual two-regulator pressure ratio* with no average-sign estimate in its proof. The first and third use the original signed lower pressure, not a phase-quenched denominator. The bounds are volume-subextensive, not a current-relative estimate.

## A smooth pointwise upper comparator with a uniform gap

Write \(q_p=\operatorname{tr}_{\bf2}U_p/2\), \(f_x=\sum_{p:\operatorname{dist}(x,p)\le6}(1-q_p^2)\), and \(\tau=1/(4\cdot240^2)\). Choose fixed smooth \(\chi\colon[0,\infty)\to[0,1]\), zero for inputs at most \(\tau/2\), one at or above \(\tau\). The scalar multiplication \(\widetilde P(x)=\chi(f_x) I_{12}\) obeys \(P_{\rm bad}\preceq\widetilde P\preceq I\) since \(\|\operatorname{Ad}U_p-I\|^2=4(1-q_p^2)\). Every first or mixed second derivative with respect to unit link generators is bounded by a cutoff-independent constant and supported within fixed distance of the differentiated link(s), by the fixed-size plaquette products and smooth cutoff. Mixed mask derivatives vanish for sufficiently separated links. On a fixed pure small-fundamental-chord admissible event \(\mathcal A_\rho\) with \(|I-U_p|\le\rho\) for all faces and \(L\rho^2\le\tau/2\) (\(L\) maximum number of faces in a radius-six neighborhood), both masks vanish.

Set \(\widetilde G=H+i\widetilde P\). On a unit vector with \(s=\|\widetilde Gv\|\le1\), positivity gives \(\|\widetilde P v\|^2\le\langle v,\widetilde P v\rangle\le s\), hence \(\|Hv\|^2\le4s\). The heavy square bound \(H^2\succeq I/8+W-60P_{\rm bad}\) implies \(\|Hv\|^2\ge1/8-60s\), so the same \(1/512\) regular floor holds as for the sharp chart. For \(H+iP_u\) interpolating from \(\theta P_{\rm bad}\) to \(\widetilde P\), \(P_u\succeq\theta P_{\rm bad}\) gives the same argument with \(60s/\theta\), a positive floor for each fixed \(\theta>0\). Along any such monotone interpolation, writing \(Q=H+iP_u\),
\[
 \partial_u\log|\det Q|
  =\operatorname{Re}\operatorname{Tr}(iQ^{-1}\dot P_u)
  =\operatorname{Tr}(Q^{-*}P_u Q^{-1}\dot P_u)\ge0 .
\]
Thus \(v_\theta\le\widetilde v:=|\det \widetilde G|^{1/2}\) uniformly including \(\theta=0\) by continuity, and on \(\mathcal A_\rho\), \(v_\theta=\widetilde v\) for all \(\theta\).

## Local curvature control for the smooth comparator, with no phase path

Let \(A=\widetilde G^\dagger\widetilde G\), and \(\ell_x=\tfrac14\operatorname{tr}_{x}\log A\), so \(\log\widetilde v=\sum_x\ell_x\). \(A\) has fixed hopping range, bounded norm and fixed positive floor. Use
\[
 \log A=\int_0^\infty[(1+s)^{-1}I-(A+s)^{-1}]\,ds.
\]
Conjugating by a real exponential distance weight of sufficiently small fixed slope costs \(O(\text{slope})\) in \(A\), uniformly in \(s\), so \((A+s)^{-1}\) has block bound \(C(g^2+s)^{-1}e^{-a\,\mathrm{dist}}\), \(g=1/512\). Differentiate each resolvent twice; nonzero terms have a path from \(x\) through both link neighborhoods and back, or one support neighborhood if the mixed derivative of \(A\) is nonzero. Their \((g^2+s)^{-2}\) or \((g^2+s)^{-3}\) factors are integrable. Hence
\[
 |\partial_e\partial_f\ell_x|\le C e^{-a'(\operatorname{dist}(x,e)+\operatorname{dist}(x,f))}.
\]
Adjoint global-color invariance forces the first derivative at the flat adjoint field to vanish for each link. For each \(x\), use its coordinate-order axial frame in a nonwrapping local cube; join the framed links to identity by shortest adjoint rotations. A single unit displacement commuted through the later path segments costs \(O(1+r)\) plaquette chords at radius \(r\); sum the squared chord losses using Taylor, Cauchy–Schwarz and the exponential Hessian bound. The distant links outside radius \(N/8\) cost \(O(e^{-a''N})\) at each root. This is exactly the axial counting in [regular reference section (1)](regular_reference_ward_moments.md), but using the positive fixed heavy log modulus instead of a phase path. Both the original AP signs and spatial seams stay unchanged under the site frame. It gives
\[
 |\log(\widetilde v/p_{\rm flat})|
 \le C\left[\sum_p(1-q_p^2)+V e^{-a''N}\right]
 \le C'[E+V e^{-a''N}],
 \qquad p_{\rm flat}=p_{m=-1/2}(I)>0 .
\]

## Original signed pressure and actual two-regulator estimates

The immutable [signed pressure theorem](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/october_ym_majorana_20261124/wilson/signed_window/fixed_negative_mass_pressure.md) covers compact bare-mass subintervals of \((-1,\infty)\) with canonical Wilson normalization, at \(\beta=4\log N/K_0\). Its [sharper kinetic comparison](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/october_ym_majorana_20261124/wilson/signed_window/fixed_negative_mass_pressure_review.md) upgrades the signed pressure error to \(C\beta^{-1/5}+C/N\) on the stated intervals (here \(m=-1/2,\ K_0=1\)). The original flat trace \(p_{\rm flat}\) lies between \(\|F(I,m)\|^N\) and \(2^{6N^3}\|F(I,m)\|^N\), so \(Z\ge p_{\rm flat}Z_g(\beta)e^{-CV(\beta^{-1/5}+N^{-1})}\). The curvature comparator gives \(Z_\theta\le p_{\rm flat} e^{CV e^{-cN}} Z_g(\beta-C)\). The pure fixed-stiffness shift costs \(e^{CV/\beta}\) by the pure mean energy estimate. This proves the upper \(R_\theta\); the lower follows from \(v_\theta\ge|p|\) and triangle inequality.

For normalization within the regulator family, lower-bound \(Z_\theta\) by integrating on \(\mathcal A_\rho\) where the two regulators vanish. The same curvature bound yields \(Z_\theta\ge p_{\rm flat}e^{-CV e^{-cN}}Z_g(\beta+C)\,\Pr_{g,\beta+C}(\mathcal A_\rho)\). The [pure periodic box/admissibility estimate (2)](admissible_absolute_pressure.md) for \(|b-\beta|\le C_0\) gives \(-\log\Pr_{g,\beta+C}(\mathcal A_\rho)\le C_\rho V e^{-c_\rho\beta}\). Hence the positive actual \(v_\theta\) law dominates no foreign reference but is *upper bounded* in likelihood by \(e^{CV/\beta}\) times pure probability at \(\beta-C\), uniformly in all \(\theta\). No lower bound for a pointwise physical Pf is used.

Each site of \(S_{\rm bad}\) requires a fixed positive fundamental defect \(\delta_*>0\), each plaquette serving boundedly many sites. Choose a common temporal axis for at least half the faces, then apply the immutable [pure temporal plaquette transfer exponential bound (4)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/october_ym_majorana_20261124/wilson/signed_window/temporal_plaquette_transfer.md) at \(b=\beta-C\) to any fixed choice of \(h\) such faces. Including the union bound over choices and axes, the pure probability is at most \(4\binom{3V}h (2^{3/2}e^{-b\delta_*/2})^h\), with \(h\) a fixed fraction of the required site count rounded down. Entropy per face is \(O(\log\beta)\) when \(h\gtrsim V/\beta^2\). Absorbing the regulator law cost \(e^{CV/\beta}\) proves \(\mathbb E_\theta |S_{\rm bad}|\le C V/\beta^2\) uniformly; the tail above \(K V/\beta^2\) is \(\le e^{-B V/\beta}\) for sufficiently large \(K\), and \(|S_{\rm bad}|\le V\). Instead using the signed denominator cost \(e^{CV(\beta^{-1/5}+N^{-1})}\) gives the stated original-normalized large-count estimate with \(h\asymp V\beta^{-6/5}\).

The exact derivative in [defect clip pressure reduction](WILSON_HEAVY_NATIVE_DEFECT_CLIP_PRESSURE.md) counts each of at most \(6|S_{\rm bad}|\) pairs with factor in \([0,1]\). Thus \(\theta\partial_\theta\log R_\theta\le C V/\beta^2\), and integrating in \(\log\theta\) gives the claimed uniform two-regulator pressure ratio. For example fixing \(c=2,\ \theta\le1/2,\ \rho\le\theta\), the two-pressure rare *soft-count* test has regulator-law bound \(e^{C V/\beta^2}\,r^{-k}\), with \(r\) in the prior note uniformly \(>1\). The two absolute values compared are the actual AP defect regulator integrals, not asymptotics of a free shifted mass.

These estimates do not resolve the many-volume \(e^{CV\beta^{-1/5}}\) overhead at the much smaller Ward current scale, or the geometry and orientation of the configurations with few soft pairs. No physical heavy endpoint sign or score follows.
