# Original reflection contact: local counterterm matching with cutoff estimates

Same Wilson–Majorana regulator and physical one-antiperiodic ordinary trace as the [pinned coherent map](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/f368a97fba6afa57ba472e898fe71144a4a1aa5d/n1/research/cliff40_20261126/15/b08_running_domain/signal/sources/source_transfer_theorem.md). This addresses the fixed-slice coherent collision separately from the already positive endpoint-touching electric clover. In particular a fermion pin is not silently placed into an unrestricted reflection-positive boundary algebra.

## 1. Local exact bracketing of the coherent collision

Write \(b=\mu I-A_s\), \(\mu=4+m\), \(A_s=\frac12\sum_{i=1}^3(T_i+T_i^\dagger)\) for the physical spatial adjoint shifts in the coherent slice. On the original signed cap \(-1/2592\le m\le1/2592\), set \(\alpha=2591/2592\), \(\mu_*=4-1/2592\), \(q_*=3/\mu_*<1\). For any \(L\ge1\), define finite path polynomials
\[
 B_L^-=\frac1\mu\sum_{k=0}^{2L-1}(A_s/\mu)^k,\qquad
 B_L^+=B_L^-+\epsilon_L I,\qquad \epsilon_L=\alpha^{-1}q_*^{2L}.
\]
All original links are retained with their gauge transports; this is solely a counterterm approximation, not a change to the lattice action. Since \(b^{-1}-B_L^-=(A_s/\mu)^{2L}b^{-1}\) is a product of commuting nonnegative operators,
\[
 0\preceq b^{-1}-B_L^-\preceq\epsilon_LI,\qquad
 0\preceq B_L^+-b^{-1}\preceq\epsilon_LI .
\]
The finite paths have length at most \(2L-1\), and the shifted term is on-site. In particular the bounds do not require a uniform inverse of the spacetime Wilson matrix. For one Haar derivative at fixed mass, the exact norm bound for the tail is
\[
 \bigl\|\partial_e(b^{-1}-B_L^-)\bigr\|
 \le \frac{\|\partial_e b\|}{\mu^2}
 \left[\frac{2L\,q_*^{2L-1}}{1-q_*}+\frac{q_*^{2L}}{(1-q_*)^2}\right] .
\]
Indeed differentiate the norm-convergent Neumann tail term by term, leaving the \(k\) operator positions of the derivative independent. The \(B_L^+\) remainder has the same derivative estimate. This retains differentiated contact errors for one local Ward insertion rather than just an error for the scalar expectation.

Let \(O_i=f_i(U)\cdot\psi(0)\) be any finite collection of smooth gauge-invariant fixed-slice odd pins with bounded spatial \(\ell^2\) coefficient; the complex coefficient is conjugated under the original antilinear order-reversing reflection. In canonical units let \(a_i=F^{-1/2}c(f_i)F^{1/2}\). The literal fixed-slice Berezin product is
\[
 \widehat{(\Theta O_i)O_j}=a_i^\dagger a_j-\langle f_i,b^{-1}f_j\rangle I .
\]
Thus adding the **exact** contact recovers the boundary point-split operator Gram. Adding instead \(\langle f_i,B_L^+f_j\rangle I\) yields a positive Gram plus the nonnegative block-multiplication form of \(B_L^+-b^{-1}\). Positivity here is for that *specified contact-completed product*, not for the literal fixed-slice algebra.

The same identity retains **both** coherent components of an arbitrary fixed-slice linear Majorana pin. For \(O_i=f_i\cdot\psi+g_i\cdot\bar\psi\), use \(a_i\) to denote the entire degree-one dressed operator \(\widehat O_i\). Its exact collision is still \(a_i^\dagger a_j-\langle f_i,b^{-1}f_j\rangle I\): the \(\psi\bar\psi\) pattern is already normally ordered, and the two equal-type patterns have zero CAR contacts. Only the \(\bar\psi\psi\) term involving the annihilation coefficient \(f\) has the mixed ordered collision. Thus completion does not delete the opposite coherent spinor component; it supplies its literal value where no such contact occurs.

More generally let \(\mathcal A_i\) be original positive-time half-words outside the fermionic fixed slice. They can include a complete clover pinned at \(t=1\) whose gauge endpoint touches the cut. The contact multiplication occurs at the shared cut density, between their physical amplitudes, and not on an independently integrated gauge slice. If \(G^{\mathrm{exact}}\) is the Gram with exact contact and \(G^{(L)}\) with \(B_L^+\), then
\[
 0\preceq G^{(L)}-G^{\mathrm{exact}},\qquad
 |G^{(L)}_{ij}-G^{\mathrm{exact}}_{ij}|
 \le \epsilon_L
  \sup_U\|f_i(U)\|_2\sup_U\|f_j(U)\|_2
  \frac{\|\mathcal A_i\|_2\|\mathcal A_j\|_2}{\operatorname{Tr}_{\rm phys}T^N}.
\]
Here \(\|\mathcal A_i\|_2\) is Hilbert–Schmidt. The PSD statement follows by evaluating the block Gram on any vector of coefficients and half-amplitudes against the positive multiplication matrix \([\langle f_i,(B_L^+-b^{-1})f_j\rangle]\). Analytically this uses the actual one shared slice, \(A^{1/2}\widehat O A^{1/2}\) for its source and \(A^{1/2}\cdot A^{1/2}=A\) for the empty slot. It is not a positive reweighting of the signed Pfaffian.

There is a scale-explicit bound with a single **full native first positive-time spectator**. After the exact kinetic-centered polar equivalence, its complete \(t=1\) two-step current \(T_\chi\) gives half-amplitudes of derivative type \(X^{d/2}\mathcal B_e X^{(N-d)/2}\), \(d=1,3\), plus \(X U X^{(N-2)/2}\) with bounded \(U\). Here \(X=K^{1/2} A K^{1/2}\), and \(\mathcal B_e=\sum_a c^a(f)D_e^a\) (or its creation partner) is gauge invariant, with \(\mathcal B_e^\dagger\mathcal B_e\le3\|f\|^2 C_e\). The factors \(d=1,3\) come from the two possible derivative sides after the exact per-leaf commutation through \(A\); the canonical-force remainder is retained in \(U\). See `dressed_thermal_mark_bound.md` for the original marked transfer and `physical_local_casimir_moments.md` for its physical Casimir estimates. Hölder with \(2N/d\), \(2N/(N-d)\), and the ALT inequality for the second factor, use only the actual moment
\(\mu_2=\operatorname{Tr}_{\rm phys}((1+C_e)^2 X^N)/\operatorname{Tr}_{\rm phys}X^N\): for \(N\ge36\), \(1<N/(N-d)<2\). Including the \(1/\beta\) derivative prefactor, a fixed local full clover spectator half-amplitude divided by \(\sqrt{Z_N}\) is at most \(C(1+\mu_2^{1/2}/\beta)\), uniformly on the cap, i.e. \(O(N^{16/K+6})\) by the established coarse fixed-link Casimir bound on \(\beta=4\log N/K\); at the target \(K=1\) this is \(O(N^{22})\). This includes both electric halves, all magnetic leaves, and both coherent \(\Gamma_0\) choices. It does not place an electric fermion pin at time zero or assert that an arbitrary product of several cutoff-dependent sources has a common continuum limit.

## 2. Actual thermal running: exact leading magnetic boundary contact

Use precisely two original normalized physical inputs, at immutable commit 5884e998493c44981587568f31c21cfe000da252:

- [Spatial one-slice Maxwell law](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/october_ym_majorana_20261124/wilson/signed_window/signed_spatial_curvature_law.md), blob ffc42d0affda4063b681e3c5e9a11d6552a23495. On the isotropic cubic \(N^4\) thermal sequence, fixed \(K>0\), \(\beta_N=4\log N/K\), real \(m_N\to0\), a finite family of spatial plaquette vectors transported to a root by fixed paths **in one slice** converges against bounded continuous tests to three independent lattice Maxwell colors. It uses the positive, one-slice gauge marginal of the actual original one-AP normalized transfer, not the all-AP seam comparison. It states no joint two-time extension and no unconditional higher moments.
- [Physical mean plaquette theorem](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/october_ym_majorana_20261124/wilson/signed_window/physical_plaquette_coefficient.md), blob 145f85fbaad8d8cee6f21bc66307810f8ec26190, same isotropic cubic running and same arbitrary real **vanishing** mass, gives \(\beta_N\langle1-q_P\rangle\to3/4\) for any fixed plaquette in the actual physical normalization. Only a spatial plaquette is needed here. Neither input requires a strict subpole window; neither concerns a fixed nonvanishing negative mass or anisotropic volumes. Any torus/decomposition restrictions in those inputs are retained.

For \(U_P=q_PI-i\sigma\cdot v_P\), \(|v_P|^2=(1-q_P)(1+q_P)\). Positivity of the one-slice marginal and the mean estimate give \(q_P\to1\) in probability. Combining with the weak curvature law gives \(\beta_N(1-q_P)\Rightarrow |G_P|^2/2\), whose expectation is \(3/4\) since a single plaquette has covariance \(I_3/2\). Convergence of the means of these nonnegative variables to the limiting mean yields uniform integrability. Thus \(\beta_N|v_P|^2\le2\beta_N(1-q_P)\) is also uniformly integrable. For a fixed finite set of transported plaquettes, this upgrades weak convergence to the quadratic moments needed below, including every cross covariance by \(|X Y|\le(|X|^2+|Y|^2)/2\). It does not upgrade to arbitrary powers.

Use lattice mesh \(a=1/N\), physical spatial period one, and a smooth spatial test \(h\). In the quaternion average convention \(F_{ij}^{\rm lat}=\frac14\sum_{\rm four\ leaves}v_{ij}\) with each leaf oriented at the base, let the fixed-slice pin be the magnetic part of one ordinary coherent spin output, with unit two-spin vector \(\eta\). Use exactly the three spatial planes, in the spin blades \(G_{ij}=\gamma_i\gamma_j\) restricted to the matching \(\Gamma_0\) subspace. Choose the **tree engineering normalization**, no extra \(g_N^{-1}\) or source renormalization: the spatially integrated boundary coefficient \(f_{a,x}\) is \(a^3 a^{-7/2}h(a x)\sum_{i<j}F_{ij}^{\rm lat}(x)\eta^\dagger G_{ij}\) with the original adjoint color contraction. Any different common native convention for \(F\) multiplies the coefficient below by its overall factor squared. Then the actual physical, normalized equal-time contact obeys
\[
 a^4\beta_N\ \omega_{\rm AP}\bigl(\langle f_a,b^{-1}f_a\rangle\bigr)
 \longrightarrow \mathcal K_B\,\|h\|_{L^2(\mathbb T^3)}^2,\qquad
 \mathcal K_B=9\|\eta\|^2\, \mathcal I>0 ,
\]
where
\[
 \mathcal I=\int_{[-\pi,\pi]^4}
    \frac{\cos^2(p_1/2)\cos^2(p_2/2)(\hat p_1^2+\hat p_2^2)}
         {(\sum_{\mu=0}^3\hat p_\mu^2)\bigl(1+\sum_{i=1}^3(1-\cos p_i)\bigr)}
    \,\frac{d^4p}{(2\pi)^4},
 \qquad \hat p_\mu=2\sin(p_\mu/2).
\]
This source is the complete **magnetic** component, not the full fixed-slice electric source across a cut. The latter has no literal one-side support; it is retained instead in the admitted \(t=1\) positive-time spectator above.

Proof of the asymptotic: for fixed \(L\) expand \(B_L^-\) in its finitely many transported spatial paths. Each leads to a product of two finite-neighborhood clover coefficients transported to one root. The spatial law and the just-shown quadratic uniform integrability give the Maxwell covariance for these terms. Translation invariance and the spatial Riemann sum give \(a^3\sum_x\overline{h(a x)}h(a(x+r))\to\|h\|^2\) for each fixed lattice offset \(r\). The tail between \(B_L^-\) and \(b^{-1}\), in the scaled expectation, is \(O(q_*^{2L})\) uniformly in \(N\), since \(a^4\beta_N\omega(\|f_a\|^2)\) is bounded by the spatial mean estimate and the finite clover coefficient. Only **after** \(N\to\infty\) at fixed \(L\) take \(L\to\infty\). This needs no uniform growing-patch Maxwell theorem. In the flat coefficient the spatial hopping inverse has multiplier \([1+\sum_{i=1}^3(1-\cos p_i)]^{-1}\). The lattice Maxwell projection for the \((ij)\) plane with face-midpoint phases is \((\hat p_i^2+\hat p_j^2)/\sum_\mu\hat p_\mu^2\); averaging the four half-offset phases multiplies each clover by \(\cos(p_i/2)\cos(p_j/2)\). Different spatial planes' cross terms integrate to zero by coordinate parity, and each restricted \(G_{ij}\) has unit spin norm. This gives exactly three independent colors times three diagonal planes. Positivity is quantitative: restrict \(|p_1|\in[\pi/3,\pi/2]\), \(|p_2|\le\pi/2\); the normalized measure is \(1/12\), and the integrand there is at least \(1/(4\cdot16\cdot7)\). Thus \(1/5376\le\mathcal I\le1\).

Finally if a smooth time test \(\varphi\) contributes its first cell weight \(w_a=\int_0^a\varphi(t)\,dt\) at the boundary, then the **contact difference** between native point-split operator multiplication and the literal collapsed Berezin product is
\[
 |w_a|^2\omega(\kappa_{f_a})
  =\frac{|w_a|^2}{a^4\beta_N}
       [\mathcal K_B\|h\|^2+o(1)] .
\]
At \(\varphi(0)\ne0\) this grows as \((a^2\beta_N)^{-1}\) in this specified tree normalization. For \(\varphi(t)=O(t)\) it instead vanishes as \(O(1/\beta_N)\). This says nothing about a different \(\chi\) renormalization: a factor \(Z_\chi(a)\), including any chosen \(g_N^{-1}\), multiplies this quadratic term by \(|Z_\chi(a)|^2\). It is a contact scaling, not the scaling limit of either full positive-time or literal coincident correlation separately.

In particular a boundary smearing vanishing as \(O(t^r)\), together with \(|Z_\chi(a)|=O(a^{-s}\beta_N^\zeta)\), has contact size \(O(a^{2r-2-2s}\beta_N^{2\zeta-1})\). It vanishes for \(r>1+s\), or at \(r=1+s\) if \(\zeta<1/2\). For a separately curvature-divided convention \(Z_\chi=g_N^{-1}=\sqrt{\beta_N}/2\), the generic first-order vanishing \(\varphi'(0)\ne0\) gives a finite nonzero contact at this order, whereas stronger vanishing or the explicit local subtraction removes it.

For bounded-power normalizations \(|Z_\chi|\le a^{-s}\), the optional finite-range prescription above achieves absolute error tending to zero by taking \(L\ge[(2+2s+\rho)/(2|\log q_*|)]\log(1/a)\) for arbitrary \(\rho>0\) when there is no spectator, using the deterministic compact contact bound. With one full local \(t=1\) spectator on each half and the preceding physical half-amplitude estimate it suffices to add \(32/K+12\) (equal to \(44\) when \(K=1\)) in the numerator of the exponent. The supported contact radius \(O(a\log(1/a))\) still shrinks. The original action and propagation are unchanged; the chosen boundary completion is a new prescription that must be matched to the actual continuum/Ward source dictionary, not a proof of that dictionary.
