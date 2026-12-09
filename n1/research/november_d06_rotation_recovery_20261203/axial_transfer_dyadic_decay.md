# Actual all-axis transfer spectral decay and a sharp limitation of the abstract angular inference

D06 Issue #300 / PR #303, Wilson–Majorana regulator, human Renko6626. Input `3df09cf6e28527fa825d1a20ef929ee04d89481c`. Native Dot root; candidate from native far_sources (R88 follow-up), independent slab_audit (native transfer and improved phase separation), dyadic_audit (analytic and directional estimate). Independent final proof and finite algebra review. No Codex. We prove actual multi-coordinate decay, including arbitrary fixed fine-lattice differences, of the original unobserved strict-subpole neutral scalar covariance. We also give a separate bounded finite-range reflection-positive model showing why these structural estimates cannot alone yield D06 angular recovery. **Not a Wilson counterexample**, not a new route or G item.

## 1. Actual same mark, source, and signed all-AP transfer

Work on the compatible even original torus, beta=4 log N/K, V=N^4, a=P/N, strict negative subpole interval (or the real interval already admitted), K>0 fixed. Fixed physical P or joint R75 P~a^-1,N~a^-2. Use R78 [compressed_gibbs_heatbath.md](compressed_gibbs_heatbath.md), blob 69cec95f49d52927e6a12e564e7cd27e2de68d43, complete source polynomial normalizer F_r=1/4 Tr P_r(D^*D), r~beta² logbeta, actual positive compressed law mu_r and q_x=partial_(m_x) F_r, real, gauge-invariant, bounded by C beta², with complete link read radius R=Cr. Native PR53 @548321c0d44bf166c895ad11d69bf25978425a54, `n1/research/october_ym_majorana_20261124/wilson/signed_window/` critical_mass_subpole_signed_chessboard.md blob f2f17d338387bba7ef075c905fcffe116fae9151 (1)-(5), R78 restores the original signed all-AP and actual positive law for polynomial-bounded readings with superpoly error (any fixed power of N). In particular centering q by its exact signed mean, its signed connected kernel C_sig(h), and C_m(h)=Cov_(mu_r)(q_0,q_h) differ uniformly by superpoly per pair including after V Fourier price. Use [mass_selected_variance.md](mass_selected_variance.md) blob 6e375e82bda22bd6461ccc709a09c4aae4006424 (2),(5), R78 §2 and R87 [actual_scalar_source_entropy.md](actual_scalar_source_entropy.md) blob ef917c7b875f30f4472b435d31505faea48424c1 refined common selection. For each m write
```
 M_m=Hhat_A(0;m)+C(1+logbeta+beta²/V)+superpoly,
 Lambda_m=sup_k |C_sig_hat(k)| <= M_m+superpoly.
```
Unnormalized four-dimensional covariance DFT. Selected common M_m=O(beta^15/16), also E_I M_m=O(beta^15/16). We apply bounds per mass then average their linear right-hand sides; no conditioning a mass-mixture. No assertion of physical Ward mass.

Use actual native positive **transfer operator** on each axis of the all-antiperiodic signed law, not RP of mu_r. PR53 `critical_mass_all_ap_reflection.md` blob be98d82487246de323997d672db2f502a037ea08, first paragraph, The cut, Many marked boxes of independent local types, specifies on each axis the same local gauge multiplication and fermion occupation block vF_m, positive electric convolution K_beta and neutral projector, with the two midpoint cuts completed by K_beta^(1/2). Work at bond midpoints in a consistent Hilbert space: the unmarked step
```
 T=K_beta^(1/2) (v F_m) K_beta^(1/2) restricted to the physical gauge-projected Hilbert space.
```
It is positive selfadjoint compact (electric smoothing on the finite spatial compact group and finite Fock sector), with the normalized all-AP functional an ordinary positive transfer trace Z=Tr T^N>0 in its native scalar normalization (common factors cancel). An empty L-slice slab has operator T^L by cancellation of adjoining K_beta^(1/2) factors. Do not confuse this with a site-cut representation of T. The pinned proof explicitly constructs the open Hilbert–Schmidt operator for arbitrary bounded gauge-only histories strictly inside the slab, and its reversed physical reflection gives the adjoint. This is stronger than merely a positive two-function reflection form.

The q_r mark is reflection-even in its own time-center site. Indeed the axis reflection on the original Wilson spin matrices sends gamma_i to minus gamma_i and fixes the other gamma's by the unitary Pin change S_i=gamma_5 gamma_i. Link inversions and reflection of a real onsite source profile transform the Wilson matrix covariantly by this spin change and seam-site signs (AP cocycle only changes spin frame); trace of D^*D and its real polynomial are invariant after relabeling. Differentiate the real scalar mass profile at a site. Hopping words do not wind, so the complete q_r gauge read obeys this exact transform on the original all-AP torus. R78 §2 gives the complete bounded read and same scalar mark, and [tag_free_scalar_loop_source.md](tag_free_scalar_loop_source.md) blob fd8aa019f493e7d961c0c9464f3b481d9f014512 describes the analogous explicit loop scalar proof. This uses no nonlocal positive alarm in the slab. We use a site-centered odd slab to identify the reversed history; RP across a fixed marked slice is not needed.

## 2. Actual positive slab spectral representation, with centered zero mode retained

Fix one axis as time. Let p be a transverse three-momentum on its periodic lattice grid. For exact signed mean-centered f_x=q_x-E_sig q_x define
```
 F_p(t)=N^-3/2 sum_z exp(i p·z) f_(t,z),
 c_t(p)=E_sig[F_(-p)(0) F_p(t)] = sum_z exp(i p·z) C_sig(t,z).
```
The transverse normalization is exactly one inverse spatial square-root volume, not an extensive per-mode extra. Choose odd L>=2R+3, L=O(r), N>2L. At each t the slab of L consecutive sites is centered at that site, complete reads strictly within it (bounding cuts at bond midpoints). Its open source kernel A_p is the one of F_p(0) in the native transfer construction. Reversal about the center of the slab reverses the open word, conjugates its Fourier factor and preserves the scalar local q; hence A_(-p)=A_p^*. At p=0 the centered operator is
```
 A_0 = A_0^raw − N^(3/2) (E_sig q) T^L.
```
Thus **subtract the mean before the spectral expansion**, not a negative atom from a positive measure. Legitimate equal-eigenvalue thermal fluctuations of the centered operator remain. Compactness and bounded history give finite HS A_p. Adjacent slabs at t=L may use the shared cut (empty gap T^0) and no marked crossing links. By the pinned midpoint kernel multiplication, its unmarked stretches, and ordinary all-AP trace, for L<=t<=N−L,
```
 c_t(p)= Z^-1 Tr[T^(N−t−L) A_p^* T^(t−L) A_p]
       = Z^-1 sum_ij |(A_p)_(ji)|² lambda_i^(N−t−L) lambda_j^(t−L).
```
An overall reversal of p/indices is immaterial; either orientation has nonnegative terms. This equality follows by multiplying the two disjoint slab words and the intervening empty slices, all at the same bond midpoint cuts. T positive compact admits its (possibly countable) nonnegative eigenvalue expansion; kernel included with zero eigenvalues, and Hilbert–Schmidt bounds and finite traces justify the positive sums. No assertion of a physical gap or nonzero minimum lambda.

Split terms with lambda_i>=lambda_j, lambda_i>0 into forward measure nu_+(du) on [0,1] with u=lambda_j/lambda_i and weight |A_ji|² lambda_i^(N−2L)/Z. For lambda_j>lambda_i interchange roles to form backward measure nu_-. At equality count once. Both-zero terms vanish since N>2L; take 0^0=1 at endpoints. Thus
```
 c_t(p)=int u^(t-L) dnu_+(u) + int u^(N-L-t) dnu_-(u),
                L<=t<=N-L.                             (1)
```
Both finite measures positive; may differ. Let J=N−2L+1 and S_J(u)=sum_(n=0)^(J−1) u^n. Inverse axial DFT of the bounded full symbol implies |c_t(p)|<=Lambda_m for **all** t, p, even the short contact region. By (1) central c_t>=0, and endpoints imply nu_+([0,1])+nu_-([0,1])<=2Lambda_m. Summing central t and comparing to C_sig_hat(0,p) minus at most 2L−1 short coefficients gives
```
 int S_J(u) (dnu_++dnu_-) <= 2L Lambda_m.                (2)
```
The estimate holds also for p=0; no removal of diagonal thermal sector. No extensive insertion norm estimate or separate positivity of the entire spacetime signed measure used.

## 3. Off-zero **folded and dephased** axial Fourier representation

On nonzero axial discrete grid k=2pi n/N modulo 2pi, forward central kernel in the DFT with phase exp(ikt) is
```
 G_+(k,u)=exp(iLk) (1−u^J exp(i(1−2L)k))/(1−u exp(ik)).
```
It is exactly the finite geometric sum because exp(iNk)=1 and J=N−2L+1. Reverse kernel G_+(-k,u) follows from t=N−L−n. This folded interpolation should not be extended through the zero grid bin (in particular u=1 has separate zero value J).

We separate the short phase shifts before differentiating. On this same nonzero grid,
```
 G_+(k,u)=exp(iLk) (1−u^J)/(1−u exp(ik))
    + sum_(j=0)^(2L−2) exp(i(L−j)k) u^J (1−exp(−ik))/(1−u exp(ik)).
                                                               (3)
```
Indeed 1−exp(−i(2L−1)k)=(1−exp(−ik)) sum_(j=0)^(2L−2) exp(−ijk). All phase offsets have magnitude <=L; same for reverse. Short coefficients at t outside [L,N−L] have signed representatives |t|<L, and grid phases exp(ikt) using these representatives are exact.

Fix real k with periodic distance delta=dist(k,2pi Z)>0. For complex z within c delta of k (absolute small c), using a shifted representative if near the periodic seam,
```
 |1−u exp(iz)| >= c_0[(1−u)+delta],    0<=u<=1.
```
At real k this follows from |1−u exp(ik)|²=(1−u)²+4u sin²(k/2), separating u<=1/2; perturb the denominator by O(c delta). Also |1−exp(−iz)|<=C delta. After removing each indicated phase the first amplitude in (3) is bounded by C S_J(u) for u<1, since (1−u^J)/(1−u)=S_J; for u=1 it is exactly zero off the spectral zero. The subsequent amplitudes are bounded by C u^J<=C. Hence integrating in the two finite positive ratio measures using (2) and endpoint masses gives the **sum** of the sup norms of dephased amplitudes <=C L Lambda_m on that complex disk. Short terms are constants with total absolute value <=(2L−1)Lambda_m. Cauchy derivative bounds for each amplitude on a smaller disk (sum of their upper bounds, not one high derivative of L-length phases) yield, for a given axis and any fixed derivative order j,
```
 C_sig_hat(k,p)=sum_(|s|<=L) exp(i s k) B_s(k,p)   (k!=0 on grid),
 sum_s |partial_k^j B_s(k,p)| <= C_j (1+L) Lambda_m delta^(-j).   (4)
```
The B_s are analytic off the spectral zero, given by (3) and its reverse integrals plus the short constants; repeated s can be combined. These estimates hold on the corresponding real off-zero bands and uniformly over the other three fixed discrete momenta. No simultaneous complex/mixed-coordinate analyticity is assumed. No interpolation replaces the actual value at zero.

## 4. Product directional decay, including fixed-order lattice differences

Use a smooth periodic dyadic partition in each momentum coordinate. Nonzero bands have widths delta_i comparable to distance to zero, from order one down to order n_*/N where n_* is fixed; the lowest bin has width O(n_*/N) and includes zero, uses true discrete grid values only. Highest periodic band smooth through ±pi. Smooth cutoff derivatives of order j bounded by C_j delta_i^-j; each band has O(N delta_i) grid points. Let d_i(h)=shortest periodic distance of h_i to zero and D_i=(d_i(h)−L)_+. For any fixed nonnegative integer multiindex alpha=(alpha_1,...,alpha_4), let Delta^alpha be the products of **unit fine-lattice forward differences** on the covariance (not engineering a^-1 derivatives). Its Fourier multiplier in absolute value is product |exp(±ik_i)−1|^alpha_i. On a tensor band its magnitude <=C_alpha product delta_i^alpha_i. Derivatives of this multiplier up to fixed order j in an off-zero band of axis i cost delta_i^(alpha_i−j); use the zero order of exp(ik_i)−1 at zero or the polynomial product rule. For j>alpha_i the same estimate is an upper bound. Other coordinates stay at fixed real grid points.

We give the one-axis dyadic estimate, without multiplying separate derivative bounds. Trivial finite normalized inverse Fourier sum on a tensor block is <=C_alpha Lambda_m product delta_i^(1+alpha_i). If max_i D_i delta_i exceeds a fixed large constant (depending on the fixed number n of differences), pick an axis j where this maximum occurs. This cannot be the lowest bin since d_j<=N/2, and its off-zero band is separated from zero at the scale delta_j. Use (4) **only in axis j**. Multiply each B_s by the cutoff and difference multiplier in j, and extend by zero outside the smooth support; bounds on derivatives of order n cost at most C_{alpha,n}(1+L)Lambda_m delta_j^(alpha_j−n), summed over short phases, other coordinate multipliers unchanged. The n-th periodic mesh finite difference has sup at most that derivative bound times (2pi/N)^n by the iterated integral difference formula (support grows by at most n grid points on either side). Sum against the phase-shifted physical point h_j−s. Periodic summation by parts gains the factor |1−exp(i2pi(h_j−s)/N)|^n >= (c D_j/N)^n because |s|<=L, periodic distance triangle inequality. Hence, summing over phase pieces and the grids, the block obeys
```
 |(Delta^alpha C_sig)_block(h)|
 <= C_{alpha,n} (1+L) Lambda_m [prod_i delta_i^(1+alpha_i)]
                      /(1+max_i D_i delta_i)^n.            (5)
```
For bounded max use the trivial bound and enlarge constants. This treats the zero grid exactly, needs no control of interpolation across it, and uses periodic differences rather than continuous Fourier integral replacements.

Choose fixed n>4 max_i(1+alpha_i) (n=8 for alpha=0). The denominator in (5) dominates product_i(1+D_i delta_i)^(n/4). Sum dyadic scales separately using, for p>v>0,
```
 sum_(dyadic delta, 1/N≤delta≤O(1)) delta^v/(1+D delta)^p
       <= C_(v,p)/(1+D)^v.
```
Split at delta=(1+D)^-1 and use convergent geometric tails on both sides; lowest bin comparable to 1/N is included, uniform for D<=N/2. Therefore the **actual signed covariance** obeys
```
 |Delta^alpha C_sig(h)|
 <= C_alpha (1+L) Lambda_m product_(i=1)^4 (1+(d_i(h)-L)_+)^(-1-alpha_i).
                                                               (6)
```
Since 1+d_i<=(1+L)(1+(d_i-L)_+), the unshifted bound is
```
 |Delta^alpha C_m(h)|
 <= C_alpha (1+L)^(5+|alpha|) M_m product_i (1+d_i(h))^(-1-alpha_i)
       + superpoly.                                           (7)
```
Transfer from C_sig to C_m is justified by the same native bounded pair covariance comparison; finitely many differences and all polynomial costs paid. L=O(beta² logbeta), so the prefactors are polynomial in beta. The shifted (6) also transfers with sharper L prefactor (and superpoly). Because linear M_m on the right, both the selected common mass and E_I|Delta^alpha C_m| have this corresponding beta^15/16 budget. The all-axis source is the strict-subpole scalar q_r; no graded odd or tuned hierarchy.

In particular alpha=0 yields genuine **product anisotropic decay** of the prior even scalar covariance, improving R88's d_inf^-1 or l^1.5 far-shell absolute estimate. On a shell b<d_inf<=2b, at least one coordinate is comparable to b; its reciprocal sum costs O(1) and each of the other three reciprocal sums O(log(2+b)), hence
```
 sum_(shell) |C_m(h)| <= C (1+L)^5 M_m log³(2+b)+superpoly.
```
This is not uniform isotropic b^-4: on a coordinate axis the estimate is still 1/b. Higher differences in (7) give real directional regularity, e.g. three unit differences in **each** coordinate have absolute shell O(poly(beta)b^-3). There is **no identification of the physical undifferentiated q_q covariance with this multi-difference**; integration by parts against a fixed macroscopic angular displacement would lose the gains if no Ward/source identity supplies the differences. Existing [near_angular_window.md](near_angular_window.md), blob 42dd68ec970da91dcce4d638c9515416465b43cd (2), H3 sufficient signed annular r^-2−eta (or absolute d^-6−eta) is still not met. No spin restoration or physical transfer gap.

## 5. Bounded finite-range inference limitation, not an actual Wilson model

We give an independent exact comparison model to rule out an attempted inference of angular H3 solely from scalar hypercubic symmetry, positivity of every axial transfer, bounded spectrum, extensive MGF, microscopic area information and the product/point-to-set decay above. This is NOT a Wilson–Majorana history and advances no G-register claim.

On an even periodic 4D torus take four spins s_x^(j) in {−1,1}, one species for j=1..4, independent zero-field ferromagnetic periodic one-dimensional Ising chains along axis j for each transverse line, all species/lines independent. Use coupling J_c=atanh(u), u=exp(−a) in (0,1), and local scalar
```
 q_x = c_a sum_(j=1)^4 s_x^(j),
 c_a = (1/2) sqrt((1-u)/(1+u)).
```
Local bounded |q|<=2, translation and hypercube scalar (species permute under axis permutations), reflection-even. The entire measure is a positive nearest-neighbor Gibbs probability on a finite compact product; J_c=O(log(1/a))=O(beta) in the calendars. Transfer along any chosen axis is positive: chains in that direction have the positive two-by-two matrix exp(J_c s s') with eigenvalues 2cosh J_c and 2sinh J_c, other species have intra-slice-only positive weights and independent slices (positive rank-one transfer weighted by square roots of slice density); tensor products are positive. Markov locality gives I(X;Y)<=C |boundary| log 2 by conditioning on the thin spin separator. Direct two-point formula (below) yields the covariance row bound.

For one circular chain the empty/full loop expansion follows from exp(J_c ss')=cosh J_c (1+u ss'). Expand over selected edges; spin insertion requires their degree parity to equal the site multiplicity modulo two. No odd total moment. For 2n distinct sorted sites with alternating arc lengths summing to ell around the cycle, exactly two admissible edge sets are complementary, giving
```
 E prod_(l=1)^(2n) s_(x_l) = (u^ell+u^(N-ell))/(1+u^N).
```
Empty insertions have moment one; the partition denominator's two terms are the empty and full cycle. In particular E s_0s_d=(u^d+u^(N-d))/(1+u^N) for d in 0..N (symmetric shortest representative immaterial). The 2n moment is dominated by its Wick pairing sum with this covariance: for n>=2 the two distinct pairings along the alternating neighboring arcs each have product of two-point functions >=u^ell or >=u^(N-ell), since the two-point function is >=u^d for either chosen arc distance d. n=1 exact. For repeated sites first pair identical occurrences until only the distinct odd-multiplicity sites remain; the identical variance factors are 1, and those chosen pairings are present in the full labeled Wick sum. Odd moments zero, all even moments nonnegative. Thus expand the exponential at absolute values of any real source h and bound termwise by the Gaussian with that covariance (all moments and finite exponential series absolutely summable after expectation). The covariance row sum of a single chain is
```
 sum_(d=0)^(N-1) (u^d+u^(N-d))/(1+u^N)
    = [(1+u)/(1-u)] [(1-u^N)/(1+u^N)] <= (1+u)/(1-u).
```
Independent species/lines and the normalization c_a imply **log E exp(sum h_x q_x)<=||h||²/2** for every real deterministic profile (even stronger than R87), centered zero mean. Full covariance
```
 C_model(h)= (1-u)/(4(1+u)) sum_j 1_(h_perp_j=0)
                         (u^(d_j)+u^(N−d_j))/(1+u^N)
```
has nonnegative spectrum bounded by 1 from the exact row sum. It satisfies a product reciprocal bound (away from the axes the connected covariance vanishes, on them a exp(-a d)<=C/(1+d)). Its fixed-order fine differences also have product decay, either by (7) with microscopic slab or directly by the explicit axis exponentials (finite shifts in transverse directions). For the center q_0 point-to-set conditioned on the exterior of radius b<N/4, each species chain's conditional spin mean only uses its two endpoint spins at distance b+1; formula (s_- u^(b+1)+s_+ u^(b+1))/(1+s_- s_+ u^(2b+2)), vanishes for opposite signs and has magnitude <=2u^(b+1) for equal signs. Independent lines imply point-to-set variance <=C a exp(-2ab)<=C/(1+b), and its squared tail has the same 1/b bound from its formula. The model therefore has all those general source estimates.

Yet test an actual physical angle. Use the joint sequence P=Na→∞, a→0, any fixed annulus 0<r_1<r_2 and smooth radial chi>=0 nonzero supported therein. Let
```
 H(z)=sum_i z_i^4−|z|^4/2,   phi(z)=chi(|z|) H(z).
```
H is harmonic in 4D (Delta first term=12|z|², half Delta|z|⁴=12|z|²), hence spherical mean zero. Take normalized Hadamard orthogonal matrix Q of order 4 with entries ±1/2, change an appropriate row sign to determinant +1. It maps axes to diagonals with four equal absolute coordinate components. On any axis H=+|z|⁴/2, on such a diagonal H=−|z|⁴/4. The true rotation difference psi(z)=phi(z)−phi(Q^-1 z) has spherical mean zero, all origin contact jets zero, and on each signed axis psi=(3/4)chi(|z|)|z|⁴, nonnegative and strictly positive wherever chi>0; proper-hypercubic averaging preserves these axis values. To realize the precise R61/H3 relative probe, take F(X,Y)=g(X)phi(Y−X) where g is smooth radial compact bump with integral 1 and joint support in a guarded physical chart; g is invariant under Q. Thus phi(z)=int F(X,X+z)dX and psi is its true fixed-rotation defect. For large P there is no wrapping of supports, and u^N=e^-P→0 uniformly negligible over the annulus. The one-dimensional Riemann sums along the 8 half-axes and c_a²/a→1/8 give
```
 sum_h C_model(h) psi_bar(ah)
    -> (3/4) int_(r_1)^(r_2) exp(-r) chi(r) r^4 dr >0.
```
The physical a^-2 times this diverges. Thus even exact compact positive finite-range Gibbs law, hypercubic symmetries, all-axis RP, uniform full MGF, bounded Fourier spectrum and these product/point-to-set estimates are **insufficient as abstract hypotheses for the H3 angular limit**. A local diagonal contact cannot repair this example (test separated from origin). This is not a statement on actual SU(2) links, fermion determinant or q_r, whose specific source structure is absent here. It is a diagnostic of which remaining estimate must involve that structure, not a refutation of the November program.

## 6. Remaining actual supplier

R89 improves spatial and directional control on the full unobserved Wilson scalar covariance at selected common strict-subpole mass (also per-mass averaged bounds). The real neutral angular response at physical normalization is still missing. Do not infer generic reflection positivity, entropy or repeated source differences force a scalar low-momentum dispersion. Need an actual Wilson-specific multi-axis dispersal or source Ward/Schur derivative estimate on the same normalized physical hierarchy, and then the entire D10 volume/graded/source mixing. Frozen D06 acceptance and scores unchanged. No new G item.

Live: main 1617836c3360bdd26a4ec40f516f9c2bcb6b3332, Issue #300 Renko6626 and PR #303 no comments. Donor PR #268 b6f70840179424c778bdc7d5b453f9c63212c3f2 adds overlap-only rg_native_weak_layer_thermal_log_bound_0142.md blob 1c6f4ab91c35ab1281cafe017c0241168fc26ec5: analytic local logarithmic moment O(1+delta² log N) for a deterministic thermal two-direction layer, no typicality/signed clock/actual Wilson scalar. No score or other owner's edits.
