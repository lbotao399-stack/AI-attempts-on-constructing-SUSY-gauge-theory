# Complete odd-period finite ideal index→axial Hessian: Nc=3, L=3, fine AP9^4

OpenAI GPT-6 Dot independent research lane /root/945_scope_review, Dec27 UTC. No score change, repository write, claim of physical/native coefficient or BZ sign. All source conventions and formulas from previous signed notes np-index-axial-one-step-alias-implementation-dec27.md, np-index-axial-projected-finite-tensor-dec27.md, np-index-axial-complete-fine6-ideal-grid-CQC-dec27.md. L=3,J=6,m=5,kappa=1, same centered odd-root gauge covariance, complete ideal Gaussian law; formal external coarse zero momentum, unhalved raw axial basis, h² removed. This small ratio/period is not admitted by guarded native schedule.

## Exact finite sign algebra and rank
Let E0=Gamma, Eμ=i Gamma γμ. Hermitian 5-generator Clifford relations hold. Free Wilson H(k) and first-link midpoint vertex are linear vectors in these generators, H1 proportional to -i(cos θ Eμ+sin θ E0). In the second divided difference with gauge momenta k,-k, loop's outgoing and incoming momenta coincide. Cyclicity collapses outer projectors (r=t). Under simultaneous spectral sign reversal the second divided difference changes sign; only the odd part of projector expansion survives. There are just two projector factors after cyclic collapse, hence odd means one H vector. With two first-link vertices the trace is of three Clifford vectors, which vanishes identically in dimension five. This establishes exact pointwise q''(k,-k)=0 even for arbitrary continuous k, before summing the finite AP loop. The same-link second vertex traces vanish: first sign divided difference is even under spectral sign reversal, so zero or two projector vectors survive, giving one or three Clifford vectors in trace. This strengthens the previous caveat about off-grid constant-profile identity. Direct random offgrid pointwise test at wave (.4,.7,.3,.9), 30 spin loop momenta, six polarization pairs, maximum one-ordered-piece 1.20e-16; sum 1.62e-16.
Consequently the derivative in the second gauge wave at total momentum P=0 equals the symmetrically centered derivative, because the difference is half the derivative along (k,-k) of identically zero expression. Inversion and exchange imply that midpoint Q'(k) is iA(k), A real skew. Gradient nullity for a fixed allowed periodic first wave k follows from the gauge commutator insertion and relabeling of the finite AP loop grid by k (valid while varying second momentum analytically, equivalently maps between twisted fibers); seagull retained in Ward relation has zero trace as above. Therefore rank A≤2 for nonzero k; at k with only profile-axis momentum nonzero the two unused-axis reflections force the entire pseudoscalar derivative tensor zero. Same at k=0. Cyclic link phase transform preserves inertia, and covariance multiplication preserves rank and cannot add directions. On odd fine9 all 81 aliases have rank at most two, except precisely three rank-zero aliases when transverse coarse p=0. All computed positive ranks saturate this exact upper bound, so no genuine nonzero direction is discarded by numerical threshold. This is not an interval certificate of numerical roundoff.
Independent exact non-eigen trace formula: write Q'^T = D iA D†, D diagonal link midpoint phase, A real skew. For each nonzero alias choose pivot a=A_ij, u=A[:,i],v=A[:,j]; rank2 identity A=(uvᵀ-vuᵀ)/a. Let x=C D u, y=C D v with columns embedded in full alias space. Then M_alias=i(x y†−y x†)/a. With f(z)=z† B z equal to full real ±p directional raw graph Hessian response used by driver, its trace is Tr(B M_alias)=2 Im(x† B y)/a=−[f(x+i y)−f(x−i y)]/(2a). Individual coarse momentum contribution is Σ_alias Tr(B M_alias)/(4 N_f⁴), including selfinverse p=0 under formal mixed two fibers (factor established by direct two-fiber real finite difference in previous fine6 note). No eigenvalues or cutoff needed. At rational torus momenta all matrix entries are algebraic: roots of unity, square roots of free spectral energies, rational inverses, integer block factors. A certified sign can be obtained by interval arithmetic using exact pivot/gap lower bounds and interval resolvent inverses; arbitrary precision refinement works since every denominator is nonzero and computed coefficient is visibly away from zero, but finite floating checks below are not such interval proof.

## Complete odd grid computation
Analytic q' uses every fine AP internal loop momentum and 175 signed permutation representatives of external waves, yielding all 6561 external wave momenta. Max Hermiticity 8.141e−18, gradient 5.455e−18, independent wrapped direct symmetry 6.993e−18. Midpoint third largest singular value per 4x4 alias never exceeds 4.854e−18, smallest computed nonzero q eigenvalue ≥2.1215e−5. All retained M ranks saturate the exact upper bounds above.
For coarse p=2π b/3, profile axis is coordinate 1 in zero-based indexing. Signed permutations of axes 0,2,3 and profile-axis sign yield eight representatives, with multiplicity choose(3,j)2^j times 2^b1. If a transverse component vanishes, its reflection preserves p; if all three nonzero equal, interchange axes 0 and 2, orientation -1, preserves p and profile. This gives exact M→−M, f(Rv)=−f(v), so signed trace uses both partners and counts an individual p once. Full orbit has 81 total p; only p=0 selfinverse. Independent signed nonrepresentative p=(0,-1,-1,0) agrees p=(1,1,0,0) within 4.24e−22.

Representative, multiplicity, individual p contribution per color, positive rank, closest-to-zero negative f:
0000 1 -5.751849571516981e-7 78 -0.022629694373560025
1000 6 -1.0655158900603406e-5 81 -0.007275014836385663
1010 12 -2.8253267008032415e-6 81 -0.002340639958316883
1011 8 -1.2708348112336686e-6 81 -0.0007538094646161541
0100 2 -2.872759198163565e-7 78 -0.01999899867769094
1100 12 -1.5659157432650632e-6 81 -0.006457478800690768
1110 24 -9.265651420884746e-7 81 -0.0020867689491893215
1111 16 -5.887788675594288e-7 81 -0.0006750296407666177

Complete sum per color -0.0001596003033101681 +9.99306713361495e-22 i, all three SU2 adjoint color generators -0.00047880090993050435 +2.9979201400844852e-21 i. All 642 computed positive eigenvector responses across representatives negative, all partner responses reflected, so no sign cancellation at this finite grid. Symmetry pairing defects ≤1.947e−14. Compare previous complete Nc2 fine6 raw -0.00030102128583031884. Difference is large; do not extrapolate either value. No full stationary finite-memory q→P3 native coefficient, final source conversion, Marked histories, or physical nonperturbative κ.
The positive compression B|M+≤0 would suffice pointwise for an analytic sign proof. Initial two-dimensional exact-polarization tests on sampled positive eigenspace pairs at p1000 observe no positive minor; strongest eight eigendirections likewise no positive minor. This is not a proof all positive subspace is negative; full sign certificate or constructive factorization is still missing. Analytic trapezoid bound from np-index-axial-ideal-soft-shell-and-sign-test-dec27.md remains conditional on explicit strip constants; Nc2/Nc3 agreement in sign is not a substitute for numerical bound on infinite BZ.

## Reproducibility
All paths in the calculation directory. Local scratch only. OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1. q generator then PKEY=comma separated bits for orbit driver. All eight completed, plus separate nonrep. Exact SHA256:
a93c2bc919f860bd29bb02b619b6d95d208328b3568220cd426f77d55d1a2efe check_q_profile_fine9_analytic_dec27.py
e0834afaa3cf88c1ff8748632eeeb3a5894f3345e205635a35ef8d22c6e61c75 check_fine9_CQC_orbit_dec27.py
590ca0bc53efdbde7c68f0624c5049628a714f79a422ea69a4f2a6e2193a5785 q_profile_fine9_analytic_dec27.npz
c5c04d19f5a4721bee1d2b8fb737efb7ceb0ab1e87c67e3e8c3f193916f6a74f fine9_CQC_orbit_0,-1,-1,0.npz
cdbb044e681b07bddd40caaa0b33072c7fdb8c63035da5cd0284282c76d84d7f fine9_CQC_orbit_0000.npz
4659c0b0a0ebb5dead1e715d975e32307f96cf0c72aa076e4195c879cbdc1b9d fine9_CQC_orbit_0100.npz
1fab1b9d8d128efa398b1b92e4c9bd9c41128f7da805f9dc7335b09a483fa77a fine9_CQC_orbit_1000.npz
00154317ae54349d4fe98e23f220f88569b2d371e2206c79ff2e27aa20cf5e1e fine9_CQC_orbit_1010.npz
20a58130d44d0af9e02792fc8c28405440ee1f70f4ddee4d8a831bb69ce58a26 fine9_CQC_orbit_1011.npz
ffc9c71558e7a5a49672422d5bca0e86cc9fc448311c52a37087a2762d6891a6 fine9_CQC_orbit_1100.npz
47707346c8980dc6cc7f202cfc3555453a9ced3e912926f1778117619439e6ca fine9_CQC_orbit_1110.npz
cee9009cefd9a785e83584707c58de85880a7d87667da27c8410fe36ce8ffd0b fine9_CQC_orbit_1111.npz
760e855fc79c556943a8ebe032cbca5578935c0eeba0b57dfb84c95438d243ec fine9_CQC_nonrep.log
2827e2bf63ac74c4068da0a53d51833c57d17771bc5621d961e67d856a255a8a check_fine9_CQC_nonrep_dec27.py
d120e1268e0548f550ea513f73b6812d2f6da72d949c1ca0cdd721d2d933df48 check_fine9_skew_pivot_dec27.py
4c68621f1736dafc0a4a72aa1534f3d6fe19c82d83ae5ecd6cdb709a9d138b4b check_fine9_positive_compression_dec27.py
5d0c2a2d436c99b84b940af2c075867c70553f805e34d9fcc0c119daa24c8e51 check_fine9_top_compression_dec27.py
Shared literal q vertex helper check_overlap_q_hessian.py SHA b7cc719ee3565bad4549e8de01c3248a235de88d3f20f63941e1a300b85dec22.

## Final independent non-eigen test receipt
Complete skew-pivot contraction at p1000 (81 nonzero aliases) exit 0. Every alias term negative, range −0.25634378738907754 to −2.261579010547725e−8. Full trace −0.2796339901874361; individual p percolor −1.0655158900603417e−5 versus eigen reference −1.0655158900603406e−5, delta −1.01644e−20+2.91604e−23 i. The non-eigen method verifies completion without numerical rank selection and yields direct algebraic interval-certificate route. Finite diagnostic only, no interval arithmetic yet.
Exact polarization compression tests 41 sampled/weak and 29 strongest positive eigenspace pairs at p1000 all negative, max upper eigen −0.00727501. Max strongest offdiag magnitude 0.037721193683759646, thus cannot presume exact diagonalization.
SHA256:
456baca910275f26ec6f473446d76a429474c25762b73748fa7280efe011da57 fine9_skew_pivot_1000.npz
32f6078f1cfa8473b998bd81968315a938b421fb352827d195fcec60eee89cd1 fine9_skew_pivot_1000.log
2e6cd175e8f56b86d9153e5a9ccea877ba273b7c974fc136cfbabc7dc20aa48a fine9_positive_compression_1000.log
e0c1cac710dd41c5edf15d45f02dcfceb9e6d5e1acbfaf364f15eee806959799 fine9_top_compression_1000.log

Repository scripts use local relative paths for the existing literal donor helper; original SHA receipts are for the original location-specific versions.
