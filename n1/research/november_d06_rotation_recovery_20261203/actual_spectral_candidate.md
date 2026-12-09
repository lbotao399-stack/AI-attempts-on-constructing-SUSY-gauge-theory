# R102: nonzero external Matsubara directions pay the entire collective ultrasoft true gap sector

D06, Issue #300 / PR #303, original Wilson–Majorana all-AP scalar, at bd59a45a1b48d021b885cb7f7d531001a2894a89. Candidate by native Astra, no Codex. This is an **alternative decomposition** of the same physical H3 test, not a claim about contributions in R101's *position* charts. Fixed P=Na with the guard for lifting the fixed compact test, or the growing-P calendar N^{-1}=36a², P~a^{-1}. At the R96 common selected mass, or after the established normalized per-mass average, put B_m=1+Hhat_log(0,0) in normalized first-additive units; B_m or its average is O(β^(1/3)). No tuned-mass conclusion.

**Paid subset of this decomposition.** All static pairs and all positive true transfer gaps h≤g=o(a²β^(-1/6)), with *all* transverse neutral momenta and both thermal arcs, are negligible in the physical a^-2 angular response. More generally on the joint calendar, for h≤a^(1+δ), |p|≤a^(1+ε), 0≤δ,ε≤1 and **2δ+3ε>2**, their total is o(1). The physical h~a and p~a collective window is not closed. See §4 for a positive contact-free finite-Matsubara readout of its true spectral mass, not an evaluated physical bound.

## 1. Exact transfer clock normalized by its DC value

Use actual complete site insertion of R90 and R100 (r100_full_mass_contact_candidate.md, 7971f3653004e595169240354d26f1ab34ecf507), native scalar_time_moment.md 52c8fa82149030dbbca621587a5b483aca991637 and R101 far_transfer_candidate.md 8eecfb431ea3751ecf95ead4514eab20d84990ac. Source is normalized by the **positive polar of the original complete additive tangent** in each of four all-AP quantization directions. Use the parity-even real spatial clock of the symmetrized observable at transverse momentum p: the two real Fourier profiles combine (or average p with -p); absolute spectral measures, not oscillating weights, then govern time differences. All four coordinate representations describe the same physical Euclidean logarithmic Hessian in first-additive units; changing to the complete additive Hessian changes only a spacetime point contact. Bare additive equal-time Gram dominance is not used.

For fixed p, an h>0 transfer pair supplies at t=0,...,N-1 a nonnegative multiple of r^t+r^(N-t), r=e^-h. Fourier summation at native integer axial frequency u=2πj/N gives (1-r^N)(1-r²)/(1-2r cos u+r²). Thus **without infinite-time approximation** its value divided by its DC value is
[
    s/(s+z(u)),qquad s=4\sinh^2(h/2),\quad z(u)=4\sin^2(u/2).
]
The equal-gap pairs supply only an atom at u=0, counted once. Thus with a separate equal-slice excess E_i(p), the physical complete Fourier Hessian has the clock representation
[
 H(q)=E_i(p)+d_i(p){\bf1}_{u=0}+\int_{h>0}\frac{s}{s+z(u)}\,d\sigma_{i,p}(h).
]
Here σ already includes the two-arc **DC** weight, not a forward probability measure. For logmass E_i(p) is nonnegative by the actual contact inequality; 0≤d_i(p)+||σ_i,p||≤H_i(0,p)≤B_m by signed chessboard, with identical bounds on averaged nonnegative measures. For additive mass the local shift of E does not change d or σ. This step works with the full native physical transfer, not a configurationwise positive Pfaffian or commuting spectral resolutions across time normals.

## 2. Global four-direction external-frequency partition

Take the fixed, smooth, compact physical angular test Ψ after hypercubic averaging, with vanishing spherical mean on every sphere, and its H3 vanishing jets at the origin. Put w_N(q)=N^-4 Σ_x exp(iq.x) Ψ(ax). The response is a^-2 Σ_q w_N(q) H(q). For nonzero centered q on the native periodic scalar grid choose α_i(q) equally among the maximizers of |q_i| (ties shared) and zero otherwise. This discontinuous but bounded **finite Fourier weighting** needs no real-space smoothness. Set α_i(0)=1/4. Since Σ_i α_i=1, replacing H(q) by the α-weighted true axial clock expansion is exact. At q≠0 every active u is nonzero, |u|≥|q|/2, z(u)≥c|q|² even at Nyquist. No static pair at any p contributes. At q=0 the total static or positive-gap cost is ≤a^-2 |w_N(0)| B_m. It is superalgebraic by cubature below. This does **not** assert that static transfer atoms vanish as operators; it is the original susceptibility read through a nonzero axial Matsubara coordinate.

At q≠0 the contribution of h≤g≤1 at each active clock satisfies
[
 0\le \int_{0<h≤g} s/(s+z(u))\,dσ_{i,p}
 \le C B_m\min(1,g²/|q|²).
]
This yields absolute H3 cost ≤ C_Ψ B_m g² a^-4 + O(a^M B_m) for arbitrary M. Proof of the normalization, including very small external bins: Poisson summation on the guard gives w_N(q)=P^-4 Σ_l Ψhat((q+2πl)/a) with unnormalized continuum transform (either sign convention). The principal transform satisfies |Ψhat(ξ)|≤C_L min(|ξ|^4,1)(1+|ξ|)^(-L): mean and odd moments vanish, all quadratics vanish because coordinate symmetry makes the diagonal moments equal and their trace is the radial integral of |x|²Ψ; off-diagonal moments vanish by reflection (proper signed permutations suffice through degree three). Distant aliases have uniform O_L(P^-4 a^L), all q; at zero only aliases remain. For the principal term P^-4 Σ_{q≠0}|Ψhat(q/a)|/|q|²≤C a^-2 uniformly for P bounded below, by summing a bounded rapidly decreasing integrand in four dimensions on the 2π/P grid. For aliases |q|^-2≤C N²; since N and P are polynomial in 1/a on the stated calendars, arbitrary L absorbs this and cardinality costs. The zero bin has the same superalgebraic bound. This derivation is for the fixed physical test; no uniformity over test families with growing derivatives is assumed.

**Subset by transverse momenta, same partition.** For each i let J be an upper bound for the number of *individual transverse momenta* retained in that clock, in any chosen set; arbitrary submeasures below energy g are allowed. For each p, P^-4 Σ_{u:q≠0}|Ψhat((u,p)/a)|/|q|²≤C a^-2 P^-3: the Schwartz quotient is uniformly dominated by C_L(1+|u|/a)^(-L); its one-dimensional grid sum costs O(P). Then
[
 |\text{paid subset}|\le C_Ψ B_m g² a^{-4}\min(1,J/P³)+O_M(a^M B_m).
]
The zero-bin bound is uniform even if that bin was retained. In the joint calendar J≤C(1+Na^(1+ε))³ at |p|≤a^(1+ε), whence J/P³≤C a^(3ε) for 0≤ε≤1. Insert g=a^(1+δ): cost O(B_m a^(-2+2δ+3ε)). This simultaneous gain does not combine estimates proved with different decompositions.

## 3. Equal-time and high-gap boundary

Retain Σ_i α_i(q)E_i(p) **exactly** in this representation. It is time-independent in Fourier variables, not a transfer pair or a static time-domain atom. Even if short-range contacts are separately negligible against the unprojected position-space test, direction-dependent Fourier weights are nonlocal and do not justify discarding these contacts. In fact a common spatial quadratic contact Taylor term D|p|² would generate D Σ_i α_i(q)(|q|²-q_i²), which need not be radial; organizing it together with the residual is necessary. Nor does R101's high-h exponential suppression by a positive physical time in each *position chart* follow in these external-frequency charts. Only the exclusions and exact reductions in this note have been paid. No inference about the spectral gap of the theory or rotational invariance.

## 4. Finite physical Matsubara bandpass with exact contact/static rejection

This complementary observable directly isolates true positive-gap mass at physical scale. Fix a real cosine/sine transverse clock, choose a nonzero integer-grid axial u_* comparable to a (or the first few bins at fixed P, with fixed P-dependent constants), and j=1,...,L for any fixed L≥2. Let z_*=z(u_*), ζ_j=z(ju_*)/z_* (distinct, tending to j²), 1≤r<L, t=s/z_*. Write
[
 b(t)=t^r/\prod_{j=1}^L(t+ζ_j)
     =\sum_{j=1}^L c_j\, t/(t+ζ_j),\qquad
 c_j=(-ζ_j)^{r-1}/\prod_{l\ne j}(ζ_l-ζ_j).
]
Partial fractions after division by t give the identity; Σ c_j=0 by t→∞. For large N, ju_*≠0 modulo 2π, and the finitely many coefficients stay bounded uniformly. Hence
[
 \sum_j c_j H(ju_*,p)=\int b(s/z_*)\,dσ_{i,p}(h)\ge0 .
]
This is exact on the original signed, finite torus; the native spatial contact (including log/additive shifts) cancels exactly and *all* static thermal atoms are absent, without individual eigenvectors. For h in [c|u_*|,C|u_*|] with fixed 0<c<C, b is bounded below by a strictly positive constant, producing a rigorous upper bound for that band's DC spectral mass in terms of L true Matsubara readings. Unlike H(0,p), this readout has arbitrarily high-order UV/IR rejection: b(t)≤C min(t^r,t^{-(L-r)}). Thus for fixed 0<η<1, the h≤a^(1+η) or h≥a^(1-η) contribution to this readout is ≤C B_m [a^(2rη)+a^(2(L-r)η)] per mode, including h arbitrarily large since s is increasing. Choose fixed r and L-r to reject these two tails beyond any prescribed power. This does not bound contributions *inside* the physical transition window by o(a²), identify its isotropic part, or imply H3 from positivity. It supplies a genuine contact-free, two-sided physically resolved test for further comparison, separate from the full angular observable in sections 1–3.
