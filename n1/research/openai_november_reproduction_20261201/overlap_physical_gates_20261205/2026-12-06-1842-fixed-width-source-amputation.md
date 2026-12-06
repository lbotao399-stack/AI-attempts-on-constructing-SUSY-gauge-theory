# Fixed-width physical ternary blocking: conditional locality of the actual inverse source Hessian

Extend the independently checked massless finite-patch result to every fixed complete ternary width \(b=3^j>1\). Keep the original conditional zero-center AP Haar–Wilson/collar vacuum at a finite variable-link patch \(S\) and flat exterior, and the literal complete source map at that width. Use its actual charge-compatible transported coisometry \(Q_U\) in a local block frame, not a global dressing by a tree between all coarse blocks. At fixed depth each \(Q_U\) is supported in a bounded neighborhood of the associated coarse cell; hence \(\delta Q=Q_U-Q_0\) has finite support near the patch, enlarged by a width-dependent constant. The exact quadratic source term from [merged #410](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/410) gives
\[
 G_b=c_b I+b^{-1} Z^{-1}\int p_U Q_U D_U^{-1}Q_U^\dagger\,d\nu,\quad
 c_b=(1-b^{-1})/2,\quad \Re G_b=s_b I ,
\quad s_b=(1+b^{-1})/2 .
\]
The expectation uses the undivided two-source cofactor, also at singular histories. It is not the positive scalar law of an auxiliary block operator. Write \(G_0\) for the analogous free coarse matrix, \(F_b=G_b^{-1}\), \(F_0=G_0^{-1}\); both inverse norms are bounded by \(1/s_b\).

**Free reference.** Put \(S_0=D_0^{-1}\), \(\tau=b^{-1}/c_b\), \(P_0=Q_0^\dagger Q_0\), \(A_0=D_0+\tau P_0\). At free AP, \(D_0^\dagger D_0\) controls nearest-link covariant gradient form by the exact half-overlap dispersion \(h(p)\ge W(p)/16\). In each block choose the flat local parallel gauge (including the AP rephasing of the seam) and use the open cubic graph Poincaré inequality \(\|(I-P_0)v\|^2\le C b^2\langle v,D_0^\dagger D_0 v\rangle\). The constant can be read from the one-dimensional path-Laplacian gap \(4\sin^2(\pi/(2b))\), with tensor products. Then
\(\Re A_0=D_0^\dagger D_0+\tau P_0\succeq g_b I\) for \(g_b>0\) independent of ambient cutoff at fixed \(b\). Standard exponential conjugation of the gapped free sign kernel and finite-range \(P_0\) gives exponential locality of \(A_0^{-1}\) at fixed \(b\). Woodbury now yields
\[
 F_0=c_b^{-1}(I-\tau Q_0 A_0^{-1}Q_0^\dagger),\quad
 F_0 Q_0 S_0=c_b^{-1}Q_0 A_0^{-1},\quad
 S_0 Q_0^\dagger F_0=c_b^{-1}A_0^{-1}Q_0^\dagger.
\]
These exact identities replace every risky free massless tail *at the external amputated leg*, not inside a signed history integral. No limit through a critical eigenvalue is needed for free AP at finite \(N\).

**Conditional interacting source difference.** Let \(S_U=D_U^{-1}\) on the invertible strata, \(\Delta=D_U-D_0=W K W\), with exponential scalar weight \(W\) around the patch and \(\|K\|\le C_S\) by the gapped sign resolvent. Form \(L_U=\delta Q-Q_0 S_0\Delta\) and \(R_U=\delta Q^\dagger-\Delta S_0Q_0^\dagger\). They need not be adjoints. The exact identity
\[
Q_U S_U Q_U^\dagger-Q_0S_0Q_0^\dagger
=L_U S_U R_U+\delta Q S_0Q_0^\dagger+Q_0S_0\delta Q^\dagger-Q_0S_0\Delta S_0Q_0^\dagger
\]
follows by applying the ordinary left and right resolvent identities before splitting any term. Multiplying by the original oriented \(p_U\), all terms are polynomially continued through the singular strata. The \(b=1\) finite-patch proof gives \(\|p_U W S_U W\|\le C_S p_0\) by a skew rank-two source and Cauchy, as well as \(\int d\nu/Z\le C_S(2+\beta)^{C_S}/p_0\); these are the same fine law at any \(b\).

Multiply the displayed identity by \(F_0\) on each external side. The free identities remove \(Q_0 S_0,S_0Q_0^\dagger\); the remaining \(F_0\delta Q\) and \(\delta Q^\dagger F_0\) are exponentially anchored at the widened patch since \(F_0\) is local. More explicitly,
\(F_0 L_U=(F_0\delta Q\,W^{-1}-c_b^{-1}Q_0 A_0^{-1}W K)W\); the factor in parentheses has exponential left localization in that patch, while the analogous right factor for \(R_U F_0\) has right localization. The negative-power weight occurs only on the compact fine support of \(\delta Q\). The undivided middle \(p_U W S_U W\) has the uniform raw bound without inverse powers near a zero. Integrating gives a coarse exponential scalar weight \(\widetilde W\) and
\[
 L=F_0(G_b-G_0)F_0=\widetilde W\, M\,\widetilde W,\qquad
 \|M\|\le C_{b,S}(2+\beta)^{C_S}.
\]
Letting \(F_b=G_b^{-1}\), the second inverse identity reads \(F_b-F_0=-L+L G_0 F_b G_0 L\). Both \(\|G_0\widetilde W\|\) and \(\|\widetilde W G_0\|\) are bounded at fixed \(b,S\) by the uniform AP free inverse column estimate and finite block size. Consequently
\[
 \|P_x(F_b-F_0)P_y\|\le C_{b,S}(2+\beta)^{C_{b,S}}
  e^{-a_b[d(x,S)+d(y,S)]}.
\]
At \(\beta=4\log N\), fixed width and patch gives a polylogarithmic coefficient bound. This is exponential anchoring of the actual *averaged then amputated* quadratic source in this conditional physical fiber. The terminal \(A_0\) was only a deterministic free comparison; the native interacting law was not tilted by a terminal factor. The width dependence via the free terminal gap has not been controlled as \(b\to\infty\), nor does the statement give locality on an arbitrary rough exterior or of higher terms in the Legendre functional. No new gate or score claimed.

The companion exact finite-field replay checks the four matrix factorizations in 1,000 fixed-size test inputs (4,000 matrix equalities) without assuming commutation or normality. This replay tests signs and order, not gauge gaps or estimates.

Independent audit checked the two free-leg identities, all four terms of the coarse resolvent remainder, and the validity at original singular strata. Local transported block frames are essential: a single changed link in an optional global tree frame may alter distant rows and invalidate the finite support used here.
