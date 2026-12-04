# A source-relative heavy AP cut bound for an actual temporal bad plaquette

Keep \(m=-1/2\), \(\beta=4\log N\), original gauge projection, AP thermal seam, full Fock slice densities and ordered/coherent source contacts. Choose an original temporal plaquette and put this cut away from the AP closing gauge holonomy. In temporal gauge it is the \(U' U^{-1}\) variable on one spatial link's native convolution. Let \(K_b\) have kernel \(\exp[-b(1-\tfrac12\operatorname{tr}U)]\), \(\lambda_d(b)=2e^{-b}I_d(b)/b>0\), dimension \(d\ge1\). Class-function convolutions and their kinetic projectors commute with both endpoint gauge actions, so restoring the original gauge projection/holonomy leaves all formulas below valid. All estimates concern temporal plaquettes; no rotation swapping the physical thermal axis is assumed.

The source-free and bounded slice-word strengthening for lowering original electric couplings (possibly individually and on arbitrary slices) is already in the [immutable signed temporal-plaquette donor, (2)–(4)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/october_ym_majorana_20261124/wilson/signed_window/temporal_plaquette_transfer.md). Its operator proof extends directly to the fixed heavy bare mass: the comparison touches only \(K_b\); the positive complete canonical slice density on the compact mass interval in \((-1,\infty)\) is established in the [fixed-negative-mass transfer](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/october_ym_majorana_20261124/wilson/signed_window/fixed_negative_mass_pressure.md). In particular \(K_{\beta-\lambda}\preceq c_\beta(\lambda)K_\beta\), \(c_\beta(\lambda)=\lambda_1(\beta-\lambda)/\lambda_1(\beta)\le(\beta/(\beta-\lambda))^{3/2}\). For several strips sandwich each modified factor by the original \(K_\beta^{1/2}\) and a relative operator with this norm; Schatten Hölder on the remaining true native trace gives the product of these constants with no bulk pressure overhead. This does *not* justify a pointwise Markov argument for a signed sharp indicator.

## Sharp defect at a native marked cut

Let \(K_{\rm bad}\) be the actual convolution with kernel \(e^{-\beta E(u)}1_{\{\|\operatorname{Ad}u-I\|>\epsilon_*\}}\), with \(\epsilon_*=1/240\) the cutoff entering the heavy radius-six defect definition, and \(E(u)=1-\operatorname{tr}_{\bf2}u/2\). With class angle \(\phi\), bad means \(\phi\in(\phi_0,\pi-\phi_0)\), \(\phi_0=\arcsin(\epsilon_*/2)\); let \(e_*=1-\cos\phi_0>0\). Let \(P_J\) project onto kinetic dimensions \(d\le J\). By kernel domination of \(e^{-\lambda e_*} k_{\beta-\lambda}\) in absolute value and the Young inequality,
\[
 \|K_\beta^{-1/2}P_J K_{\rm bad}P_JK_\beta^{-1/2}\|
 \le e^{-\lambda e_*}\frac{\lambda_1(\beta-\lambda)}{\lambda_J(\beta)}
 \qquad(0\le\lambda<\beta).
\]
The Bessel adjacent inverse-ratio bound used in the [immutable sharper kinetic comparison](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/october_ym_majorana_20261124/wilson/signed_window/fixed_negative_mass_pressure_review.md) gives \(\log(\lambda_1(\beta)/\lambda_J(\beta))\le C J^2/\beta\). Thus \(\lambda=\beta/2\), \(J\le c\sqrt{e_*}\,\beta\) with sufficiently small numerical \(c\) gives a local \(2^{3/2}e^{-\beta e_*/4}\) operator loss in the low channels.

To insert this into the native marked reading, use the exact oriented endpoint tensors of [the temporal collar](ward_native_temporal_collar_and_channel_gram.md) **before multiplying by this link's kinetic factor** (or expand the finitely many actual polynomial/differentiated legs with their original signs). In Hilbert–Schmidt notation at the cut, write the contracted term as \(\operatorname{Tr}(C R^\dagger K_\mathrm{bad} L)\), with all other link, Fock, source, trace and signed-normalization pieces retained in \(R,L,C\). Let
\[
 G_Y^{\rm lo}=Y^\dagger K_\beta P_JY,\qquad
 G_Y^{\rm hi}=Y^\dagger |K_\mathrm{bad}|(1-P_J)Y,\quad Y=R,L .
\]
Then its absolute value is bounded by
\[
 e^{-\lambda e_*}\frac{\lambda_1(\beta-\lambda)}{\lambda_J(\beta)}
     \|(G_L^{\rm lo})^{1/2} C (G_R^{\rm lo})^{1/2}\|_1
 +\|(G_L^{\rm hi})^{1/2} C (G_R^{\rm hi})^{1/2}\|_1.
\]
This is polar-contraction duality on the two complete endpoints. There is **no low/high cross term** because the sharp class convolution commutes with \(P_J\) at the very cut, not because an interacting slab commutes with that projection. In particular normalized reflected norms (or the full polarized matrix trace norms) may be used directly without \(R_\theta\) or any global comparison. If only the unweighted high endpoint norms are known, they can be used after the pointwise spectral estimate \(\|K_{\rm bad}(1-P_J)\|\le C e^{-\beta e_*}/(J+1)^2\). Indeed the \(d\)th eigenvalue is
\[
 \mu_d=\frac{2}{\pi d}\int_{\phi_0}^{\pi-\phi_0}
       \sin(d\phi)\sin\phi\,e^{-\beta(1-\cos\phi)}\,d\phi,
\]
and one integration by parts takes a factor \(1/d\). The amplitude \(\sin\phi\,e^{-\beta(1-\cos\phi)}\) is unimodal because its derivative has sign \(\cos\phi-\beta\sin^2\phi\), which is negative past \(\pi/2\) and crosses at most once before it. On this integration interval its supremum and total variation are at most \(e^{-\beta e_*}\) and \(2e^{-\beta e_*}\). The high endpoint gauges are still **original same-source** quantities; none is assumed small. Current-relative sufficiency requires the displayed normalized Gram expression to be small compared with the actual numerator or determinant margin.

## Sharp full-band obstruction on the gauge-invariant space

At each fixed \(\beta>0\), the same integration by parts, followed by another in the interior, gives
\[
 \mu_d=
 \frac{2\sin\phi_0}{\pi d^2}
 [e^{-\beta(1-\cos\phi_0)}-(-1)^d e^{-\beta(1+\cos\phi_0)}]
 \cos(d\phi_0)+O_{\beta,\phi_0}(d^{-3}).
\]
The bracket magnitude is bounded below by a fixed positive amount, and \(|\cos(d\phi_0)|\) is bounded away from zero along an infinite subsequence. Meanwhile \(\lambda_d(\beta)\) decays factorially in \(d\) at fixed \(\beta\), directly from the positive Bessel series. Thus \(\sup_d|\mu_d|/\lambda_d(\beta)=\infty\): no uniform kinetic-relative operator norm for the *sharp* bad cut. This obstruction need not be confined to a nonphysical representation. Take the gauge-invariant spin network given by a single closed spatial plaquette character of dimension \(d\), with the gauge-singlet Fock vacuum, so each link along the loop lies purely in dimension \(d\); the other kinetic link factors cancel in the form ratio. The invertible original slice multiplication at each finite cutoff can be transferred to the comparison vector without changing the obstruction. This disproves any universal all-source signed Markov domination by a sharp temporal restriction, not the desired conditional tail estimate on the actual fixed Ward endpoints.

No bound on the missing actual high-channel source Grams, no unrestricted heavy Ward sign, no score.
