# Free toron-fixed centered clover artifact, quantitative cutoff and period separation

Read-only research, 26 Dec. Companion overlap_np_global_free_baseline_dec26.md §3 and check_overlap_np_literal_overlap_KJ_deterministic_Wick_dec26.py. This proof improves the earlier first-order lattice symbol reserve to quadratic for the actual centered bare stencil. No claim concerning running Gaussian histories, gauge averaging of interacting fields, arbitrary nonzero holonomy, or physical Q1 coefficient.

## Conventions

Take an isotropic n^4 periodic gauge lattice, n even, spacing a, physical side d=na. Fix the constant toron to identity, quotient exact gradients or work in transverse Feynman gauge, and delete the harmonic zero Fourier mode. The Gaussian below is the Wilson fluctuation law at the identity, not the full interacting gauge distribution. Color basis t_A=sigma_A/2, tr(t_A t_B)=delta_AB/2. Set U_mu(x)=exp(i g A_mu^A(x)t_A), g=2/sqrt(beta). The expansion beta(1-ReTr P/2) gives beta g² |d_1 A|²/8=|d_1 A|²/2. Hence unit covariance (d_1†d_1)^−1 on transverse nonzero modes. The smooth collar's exact Hessian can be included as a scalar coefficient c_beta in this rotation-invariant quadratic action; multiply each gauge covariance by c_beta^−1 and do not treat its order-g² correction as part of the tree W0. With raw clover sign as in pilot code, F=clover/g differs from the linear curl by an overall minus sign, irrelevant to this FF estimate. Physically scaled F=a^−2F_lattice; X=a^−3/2 X_lattice. A weighted-current mark built from one of each thus scales a^−7/2; a physical profile sum uses a^4 per site, and a pair uses a^8 times a^−7. This normalization is for raw free stencils, not a fitted physical supercurrent.

## Exact Fourier clover symbol and O(a²)

Take link midpoint Fourier coordinates, A_mu(x)=exp(i p·(x+e_mu/2)) A_mu(p), p in [-pi,pi]^4. The linear plaquette based at x is
 i exp(i p·(x+(e_mu+e_nu)/2)) (hat p_mu A_nu−hat p_nu A_mu),
 hat p_mu=2 sin(p_mu/2).
The four positively oriented plaquettes around x have centers x+(±e_mu±e_nu)/2; average gives
 f_mu,nu(p)=i cos(p_mu/2) cos(p_nu/2) (hat p_mu A_nu−hat p_nu A_mu).
This is the exact average, up to common sign; no e^{ip/2} factor remains on the output coordinate. A changed link Fourier convention has conjugate phases in the covariance and gives the identical periodic output symbol.

Let eta^i_{mu,nu} be any fixed orthonormal same-duality tensor basis (normalize eta with a fixed overall scalar, not dependent on p). Set F_i^+=(1/2) eta^i_{mu,nu} f_mu,nu. Then F_i^+=i b_i,nu A_nu, b_i,nu= c_nu sum_mu eta^i_{mu,nu} c_mu hat p_mu and b_i·hat p=0. The nonconjugate Fourier covariance (p paired with −p) is
 C_ij(p)=sum_nu b_i,nu(p)b_j,nu(p)/|hat p|² .
If complex same-dual basis, this is the bilinear tensor, not Hermitian pairing. Its continuum leading constant T_ij follows eta^i_{mu,nu}eta^j_{rho,nu} p_mu p_rho=T_ij p²; the antisymmetric term vanishes. c_mu even, hat p_mu=p_mu+O(p_mu³), so b_i,nu=eta^i_{mu,nu}p_mu+O(|p|³), with all differentiated symbol estimates. Quotient by |hat p|² (comparable to |p|² near 0) yields
 |∂^alpha(C_ij−T_ij)(p)|≤C_alpha |p|^{2−|alpha|}, p≠0 near 0.
C itself is smooth periodically away from 0; signs at individual BZ faces cancel between midpoint factors. Set R=C−T away from 0 and R(0)=0. R is continuous periodic. For dyadic smooth shell at radius t≤1, inverse-Fourier integration by parts M times in max coordinate gives
 |Rhat_shell(z)| ≤ C_M t^6(1+t|z|)^−M.
The complement is smooth periodically, with arbitrarily fast coefficient decay. Sum t dyadically with M>6, obtaining |Rhat(z)|≤C(1+|z|)^−6. This is absolutely summable on Z⁴. The finite discrete Fourier inverse on n⁴ sites therefore equals exact image sum, no conditional reordering. For z≠0 mod n, the covariance is
 G_a^F(az)=a^−4 [sum_{m∈Z⁴} Rhat(z+nm)−T/n⁴]
          =−T/d⁴ + E_a^F(az),
 |E_a^F(r)| ≤ C a² sum_m |r+dm|^−6.
The missing constant mode is essential: at fixed d, the continuum torus limit away from coincidence is −T/d⁴, not zero. For r represented by shortest distance from 0 modulo d, delta=|r|≤d (4 dimensions), sum_m|r+dm|^−6≤C delta^−6. This is a uniform finite-volume artifact estimate for any separated stencil positions. The resulting same-duality covariance is exactly zero in the infinite-volume continuum distribution off diagonal; opposite duality does not have this property.

## Half-overlap centered spinor and AP Fourier estimate

Use the literal massless overlap with Wilson kernel height one,
 W(p)=sum_mu(1−cos p_mu), w=W−1, omega=sqrt(w²+sum sin²p_mu),
 D=(1+(w+i gamma·sin p)/omega)/2.
Then on the AP mesh (all coordinates p_mu=2pi(k_mu+1/2)/n)
 D^−1−1=−i gamma·sin p/(omega+w).
This follows by multiplying the numerator and using omega²=w²+sin². In the centered signed source convention of the deterministic code P=−(D^−1−1) C_i, where C_i=diag(epsilon,−epsilon) in its gamma basis; transpose/charge variation changes fixed tensors but no estimates. Near zero omega+w=|p|²/2+O(|p|⁴) and sin p=p+O(|p|³). Thus
 P(p)=2i gamma·p C_i/|p|² + E(p), |∂^alpha E|≤C_alpha |p|^{1−|alpha|}.
Heavy corners smooth because w>0 there. The physical AP spin multiplier is a P(ap_phys) with Fourier physical density d^−4. Its continuum comparator is P_cont(k)=2i gamma·k C_i/|k|². This factor 2 is forced by the half-overlap convention, not a fit.

On a physical AP shell t≳d^−1, each entry of the bare spin multiplier is O(t^−1) and each momentum derivative of order j is O(t^−1−j). The shell contains ≤C (dt)^4 grid points. Using a difference in momentum of size 2pi/d, summation by parts M times in a maximal periodic separation component z gives factor ≤C(delta t)^−M; the denominator is 2|sin(pi z_mu/n)|, and max minimal coordinate ≥delta/2. For a lowest shell use the undifferentiated estimate. The quasi-periodic AP mesh does not change the summation-by-parts cancellation: the phase exp(i k·a z) is periodic on momentum translations by reciprocal lattice length. Consequently shell contribution is ≤C_M t³ min(1,(delta t)^−M). Summing low and high shells with M>3 bounds G_a^X(r)≤C delta^−3 independent of d for a≤delta. Exactly the same argument on all continuum AP shells yields the continuum separated Green function, defined by smooth dyadic summation (not an absolutely summed array of image Green functions).

For the comparison choose a smooth low momentum cutoff supported in |ak|<c and identically one on |ak|<c/2. For low shells, physical multiplier difference is O(a²t), and j derivatives cost t^−j. Corresponding shell inverse difference ≤C_M a² t⁵ min(1,(delta t)^−M). Sum M>5 gives C a² delta^−5. On the lattice high-frequency complement the physical multiplier is a times a smooth periodic function with all p derivatives bounded (cutoff removes zero). M discrete differences give C a^−3(a/delta)^M. In continuum the high AP shells t≳a^−1 have sum bounded C delta^−M a^{M−3}. These two estimates are ≤C a² delta^−5 for a≤delta and M>5. Thus |G_a^X−G_d^X|≤Ca² delta^−5 at lattice separations. This is a pointwise separated Fourier estimate at sampled sites; smooth source quadrature may be handled separately. No reliance on a conditionally convergent absolute image sum of |r|^−3.

The AP continuum finite-volume correction to the R⁴ kernel can also be bounded O(delta d^−4) for delta≤d/4 by local elliptic regularity and symmetry. Indeed subtract the fundamental solution in a ball of radius d/3: the difference is regular there, scales as d^−3 H(r/d), and is odd in r because the AP mesh is inversion symmetric and the spin multiplier is odd. H(0)=0, bounded derivative on the compact smaller ball. This stronger estimate is optional; only the uniform d-independent spin bound is needed below.

## Pair artifact

For each bare mark of form sum_A F^+_A X_A, gauge and spin are independent in this fixed Gaussian law; Wick pairing between two marks contains exactly one gauge and one spin cross contraction, not an internal contraction. Fixed spin/color reader matrices only alter the constant. For minimal periodic separation delta≥r>0, same-helicity gauge pair times spin gives
 |G_{KS,a,d}(r)|≤C [a² r^−9+d^−4 r^−3].
Subtracting the finite-volume continuum tree term −T/d⁴ multiplied by the continuum AP spin covariance leaves
 |G_{KS,a,d}−G_{KS,cont,d}|≤C a²(r^−9+d^−4r^−5)
 ≤C' a² r^−9.
General same-duality profile mixtures obey the same bound integrated against absolute profile norms. If both profiles normalized in L¹, supported with gap cr and diameter O(r), then the physical engineering normalization r^7 gives
 |r^7 <K(f_r) S(g_r)>_free|≤C[(a/r)^2+(r/d)^4].
Here lattice testing uses a⁴ sum f_r with scale r^-4; bounded C^k profiles yield uniform discrete L¹ norms. For the continuum comparator sampling discrepancy is O(a²) under smooth compact profiles: apply centered-cell second-order Taylor/trapezoidal error to smooth products on separated support, derivatives paid by r and the uniform local Green estimates. Alternatively exact finite test sampling uses the same discrete profile in both terms, leaving only Fourier artifacts. No error from the contact delta because supports have positive gap for a sufficiently small fraction of r.

Required scale for resolving a normalized order-g_R² signal: choose a/r=o(g_R) and r/d=o(g_R^{1/2}); or subtract the *exact* finite Gaussian tree W0 before coefficient extraction, keeping the separate order-two effect of changing quadratic gauge precision and normalization. These estimates do not control running history, perturbation remainder or holonomy distributions. A flat nontrivial toron changes charged momenta, possible exact zero modes, and the gauge Hessian; this proof fixes the trivial toron, not an interacting integral or other toron sectors. The physical color-singlet coefficient remains uncomputed.
