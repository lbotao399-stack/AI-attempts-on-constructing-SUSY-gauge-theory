# Actual N=42 commuting-flat annuli: a uniform charged normal gap

**Scope.** This gives explicit constants on the exact commuting flat manifold and nearby actual normal slices, not a bound on the whole near-flat volume or a joint Ward/coupling certificate. Pinned input: [PR81 regular flat Fourier modes, action and root normalization](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/43e9be571916c970549ea327bff3f362dd98b2b1/n1/research/wilson_thermal_mass_root/README.md#L27-L57), [fundamental gauge quotient conventions](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e369aa13006958f7e156467b556666ae04b7051a/n1/weak_coupling_measure.md#L16-L30), and the original Wilson fundamental action S_W=2Σ_p(2−tr_f U_p). The explicit N=42 central-chart radius R_c=10^(-11) and its rooted injectivity are established separately in [the rooted Haar chart](ward_rooted_haar_density.md). Use all four torus directions, not a single radial Cartan line.

## Flat sectors and the central-ball exclusion

A flat periodic fundamental field is determined up to site gauge by its four commuting SU(2) cycle holonomies. In a common color frame write H_mu=exp(theta_mu T_3), with theta_mu mod 4pi. This follows by parallel transport on the lifted simply connected lattice; the only path dependence on the torus is the four commuting holonomies. Define

$$
 d_\mu=\operatorname{dist}(\theta_\mu,2\pi\mathbb{Z})\in[0,\pi],
 \qquad D=(d_1^2+d_2^2+d_3^2+d_4^2)^{1/2}.
$$

These distances do not depend on Weyl reflection. D=0 is exactly the sixteen distinct fundamental central choices. At least one noncentral holonomy for D>0 has circle centralizer in SU(2); the intersection over the four remains that circle because the holonomies commute. In particular an adjoint pi rotation should not be used to introduce a spurious fundamental Weyl stabilizer. The gauge-rooted regular flat manifold still includes two axis directions. It does not include a jump to a larger continuous stabilizer at a mere subset of central holonomies unless all four are central.

Choose signed remainders b_mu with |b_mu|=d_mu and signs eps_mu=±1 such that H_mu=eps_mu exp(b_mu T_3). An exactly gauge-equivalent flat representative has fixed central seam signs eps_mu and constant small Lie rows a_mu=b_mu T_3/N. The representative has the same holonomies and is flat because all its links commute; explicit lifted parallel transport gives the gauge transformation. These constant rows are in the rooted transverse-plus-constant slice. Consequently every flat field with max d_mu≤N R_c lies in one of the sixteen closed central charts; with strict inequalities the representative lies in their open charts. In particular **every actual flat anchor outside the open central charts has D≥delta_c:=N R_c**. Conversely, for a field in a central chart its cycle is within N R_c/2 in operator norm of the corresponding central sign by fundamental product telescoping. If the field is flat this implies d_mu≤pi N R_c/2, hence D≤pi N R_c. The converse does not assume each independent path is a tree gauge direction; it uses only conjugation-invariant distance to the signs.

For N=42, delta_c=42/10^11. The noncentral region outside the small central core admits an explicit finite 34-layer dyadic stratification: delta_j=2^j delta_c for j=0,…,33, and layers delta_j≤D<delta_(j+1), with harmless boundary convention on the last. Indeed 2^33 delta_c<6<2pi<7<2^34 delta_c, while D≤2pi. It is equally possible to use any holonomy annulus with a larger declared inner radius for less conservative constants.

## Exact charge splitting and gap formula

After a unitary parallel frame choice put the holonomies in constant link form, A_mu=exp(theta_mu T_3/N); using seam signs is equivalent in the adjoint. On the complexification of the real Lie color space there are neutral 0 and conjugate charges ±1. The covariant forward shift on the mu-th direction in character (k,c) has multiplier exp(i(k_mu+c theta_mu/N)), with periodic k_mu=2pi j_mu/N. For the right-trivialized linearized plaquette array L, each character is exterior multiplication by this four-vector of multipliers minus one. On the orthogonal complement of the kernel the nonzero singular values all equal the length of the vector (the identity follows by splitting a one-form into components parallel and orthogonal to the vector). Hence

$$
 \sigma_{\mathrm{norm}}(D)
 =\min\!\left\{2\sin(\pi/N),
         \left(4\sum_\mu\sin^2(d_\mu/(2N))\right)^{1/2}\right\},
 \qquad D>0 .
$$

For the charged minimum, each k component independently cancels the nearest integer multiple of 2pi in theta_mu and leaves |b_mu|/N. No common-mode momentum constraint is missing: the finite group of cell translations is the direct Cartesian product of the four grids. For neutral modes the only zero character is k=0; the minimum positive neutral eigenvalue is attained by one first nonzero reciprocal component. In the real array the same dimensions and singular values follow after grouping conjugate characters: rank =3(3V−1)=9V−3 for D>0. At D=0 two additional charged characters become zero, giving rank 9(V−1). They are the extra six normal directions lost at the central strata, and the precise source of the small boundary scale.

From sin t≥2t/pi on [0,pi/2], and 2pi≥D, one obtains explicit lower bounds sigma_norm≥2D/(pi N)>D/(2N). Equivalently **on any annulus D≥delta>0**, the finite normal gap is at least delta/(2N) in the Lie-coefficient norm. It is also sharp in scale, since the charged expression is at most D/N by sin t≤t. For example on the whole true flat complement of the central charts, a uniform though tiny coefficient-norm floor is R_c/2=5×10^(-12); in layer j multiply that floor by 2^j. The normalization is the Lie coefficient norm on link directions and Euclidean combined two-form norm, before converting to the Frobenius link-matrix norm.

## A finite actual action bound on every such slice

For each annular flat anchor U*, let E_*=(ker L_*)^perp and U_e=exp(v_e)U_e^*, v∈E_*. Write R=max_e|v_e|. In the fundamental representation Frobenius norm gives one uniform linear floor >delta/(3N), since the Lie coefficient floor is delta/(2N) and each Lie vector contributes coefficient norm divided by sqrt(2). The exact product Taylor bound uses no profile of the flat anchor: each elementary plaquette is four exponentials with unitarily conjugated generators, and its individual Frobenius remainder is ≤(Σ_{e in p}|v_e|)^2/(4sqrt(2)). Summing squares, max(Σ|v|)^2≤16R² and Σ_p(Σ|v|)^2≤24||v||²; hence the remainder is <4R||v||. Thus **uniformly on every flat-anchor normal slice in the annulus**

$$
 R\le \frac{\delta}{24N}
 \quad\Longrightarrow\quad
 \frac{\delta^2}{36N^2}\|v\|^2\le S_W(U)\le12\|v\|^2 .
$$

The upper bound follows directly from the exact fundamental norm telescope and the six plaquettes per link; the lower bound preserves the full regulator, not just the Hessian. These are actual fields even with charged perturbations, since no normal v direction is projected away within E_*.

For the whole exact flat complement, take delta=delta_c; the width R_c/24 and quadratic coefficient R_c²/36 are explicit. For successively outer layers the widths grow geometrically. The covariant gradient on the site complement of the constant neutral stabilizer has the same first nonzero singular floor, so in the earlier local Haar chart its whitening is bounded by 2N/delta. Substituting K=8N/delta+2 into its derivative-reserve argument yields a uniform **local parameter** radius 1/(12K²) for each exact annular anchor. A change of angle near that anchor is controlled by the same Taylor bound and by at most 3 times the largest per-link angular drift in the covariant linear map. These constants can be passed to a later finite atlas; no assumption that the union exhausts the actual near-flat region is used.

Run: python3 -I -B ward_flat_annulus_fixture.py

The fixture checks exact shell/radius/mass-independent numerical reserves and symbolic charged/no-neutral rank logic. It does not estimate a full-dimensional Haar covering, overlap, distance of a rough gauge field to the flat manifold, or the signed source/vacuum remainder. In particular the full finite-g Ward bracket and the two terminal-coupling faces are still UNKNOWN.
