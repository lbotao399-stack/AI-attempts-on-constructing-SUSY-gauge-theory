# R113: original spatial gauge slice hard-clock f-sum with local electric commutators

D06 Issue #300 / PR #303, original Wilson–Majorana, input 253b357b89ff41b7df4a652c2d87f695728e4300. Root native candidate, independent review needed. We pay the actual hard-frequency transverse concentration of the purely spatial magnetic part of the original unmodified E14 stress (and other fixed-degree single-slice gauge polynomials). This does NOT bound the full electric/fermionic invariant stress, nonlocal Ward, H3 or D06.

## 1. Original two equivalent transfer placements, and the actual finite-clock f-sum

Use the original all-AP ordinary physical transfer of R89 (axial_transfer_dyadic_decay.md 96e4ef7fe389879ec7360f227d3af72d4ff88517) and R111 (spectral_stress_candidate.md 9860c490d9bef8ee1f227e0c0df65e2b463c5a9b); the one-slice factorization is explicit in all_slab_majorana_transfer.md @026868f6d646f1f81d6fb867048f63acaa0fe013, (9),(11),(13),(14). Uniform estimates below are on the same R78/R89 admitted strict-subpole mass strip and logarithmic calendar β=4 log N/K with fixed admitted K (in particular the common K_cal=1 R94/R111 window), even N, β≥1 and κ<1/6; TV=1+sp is used only there. At fixed finite cutoff (K trace class by its factorial Wilson character sum), on the full spatial link L² tensor Majorana Fock, write K for the product of positive Wilson electric central convolutions on every spatial link and C=v(U)F_kappa(U)>0 for the original spatial gauge/complete positive fermionic site multiplication matrix. M=C^(1/2), Y=M K^(1/2), T=YY*=M K M (site placement), X=Y*Y=K^(1/2) C K^(1/2) (midpoint). Restrict both to the physical Gauss-invariant subspace; all factors commute with the gauge-group action. Keep the original holonomy projector, AP closure, single physical partition Z=Tr T^N=Tr X^N>0. Equal nonzero eigenvalues of T,X and partial isometry are from Y, not a claim they commute.

Let f=Σ_x φ_x f_x be real multiplication by gauge-invariant spatial-link-polynomial marks on one time slice, real φ, fixed support/representation degree of f_x, all-field bound |f_x|≤C β^b for fixed b≥0. Includes original magnetic tensor components below. Gauge scalar f commutes with C,M, including their entire Fock part. Center by its actual scalar expectation in the ordinary trace, equivalently replace f by f−Tr(T^N f)/Z; this constant will drop from commutators. At integer clock t separated or coincident, actual connected ordinary thermal trace is
    c(t)=Z^-1 Tr(T^(N-t) f T^t f)   (centered f, t=0,...,N).
Both coincident multiplication and ordered trace are exact here because f is a bosonic single-slice scalar, not a Grassmann coincident-source map. Positivity is of the transfer, not the configuration Pfaffian.

For each nondegenerate ordered eigenvalue pair with lambda_i>lambda_j≥0 of T use q=lambda_j/lambda_i∈[0,1), w=lambda_i^N |f_ij|²/Z; both arcs contribute w(q^t+q^(N-t)). Equal eigenvalue pairs are static, and both-zero sector zero. Interpret 0^0=1; for nonzero clock u=2πk/N the positive paired Fourier sum is
    F_u(q)=(1-q^N)(1-q²)/(1-2q cos u+q²)
and the corresponding c(0)-c(1) weight is
    D(q)=(1-q)(1-q^(N-1)).
At q=0 both identities continue, static q=1 contributes zero to both. On fixed hard nodes z(u)=2−2cos u≥c*>0, denominator (1−q)^2+q z≥c'>0 uniformly q∈[0,1]; (1−q^N)/(1−q^(N−1))≤N/(N−1)≤2 for N≥2 (compare consecutive geometric averages), and (1−q²)≤2(1−q). Hence pointwise F_u≤C_c D, and the exact finite-clock hard f-sum is

    0≤ c_hat(u) ≤ C_c [c(0)-c(1)],
    2[c(0)-c(1)] = Z^-1 Tr(T^(N-1) [f,[f,T]]).                   (1)

Unnormalized clock DFT and original spatial profile normalization (φ real, sum |φ|² controlled). Trace identity uses cyclicity and no inverse of T. It is the finite-step Dirichlet sum, not an assumed commutator with log(T).

## 2. The original midpoint relative electric commutator has only local positive upper cost

Since f commutes with M, [f,[f,T]]=M [f,[f,K]] M. Form on the finite Peter-Weyl electric core
    A_x=K^(-1/2) f_x K^(1/2), A_x^*=K^(1/2) f_x K^(-1/2),
    A=Σ_x φ_x A_x, B=(A+A^*)/2, C_anti=(A-A^*)/2.
(In this section C_anti is skew adjoint on the core, unrelated to the site factor C.) K has strictly positive spin eigenvalues on every representation at finite β. Because K factorizes, A_x and A_x^* act only on the same finite link support as f_x, on the full product Hilbert including Fock identity. On the common algebra core they and all their products are well-defined: each multiplication f_x shifts spin by only a fixed finite amount on its support. The relative form of the full double commutator is

    R_f = K^(-1/2) [f,[f,K]] K^(-1/2)
        = A²+(A^*)²−2 A A^*
        = 4 C_anti² + 2[B,C_anti].                               (2)

So the quadratic form from 4 C_anti² is nonpositive, even though A need not be selfadjoint and neither K nor T commutes with f. Write B=Σ φ_x B_x, C_anti=Σ φ_x C_x, with local pieces as above. On disjoint link supports [B_x,C_y]=0 exactly, because they are operators on disjoint electric factors. They also preserve the physical Gauss Hilbert individually: invariant f_x and central K, including its inverses on the core, commute with gauge group. Thus the *positive upper part* of (2) is a sum over only O(1) overlapping support neighbors per x. No global ℓ¹ bound over f is incurred.

We give explicit control of the finite-degree relative local operator moments and domains. For one Wilson electric convolution with k(U)=exp(β Tr U/2), normalized by any common scalar, its eigenvalue on spin j is proportional to I_{2j+1}(β). For n≥1, 0<I_{n+1}/I_n<1: the integral I_n=c_n β^n int_{-1}^1 exp(βt)(1−t²)^(n−1/2) dt and derivative I_n'=I_{n+1}+n I_n/β give the ratio equal to the tilted mean t, strictly between 0 and 1. Recurrence I_n−I_{n+2}=2(n+1)I_{n+1}/β then gives
    I_n/I_{n+1} ≤1+2(n+1)/β.
Thus all ratios, in either direction, of electric eigenvalues for spin labels differing by at most a fixed half-integer degree are bounded by C_D(1+(1+j)/β)^D for fixed D. Products over fixed support multiply only finitely many ratios. By the Clebsch-Gordan product of matrix coefficients, a fixed rep-degree f_x has nonzero spin-label blocks only if every spin changes by at most its rep degree, with O(1) such neighboring label tuples. Cauchy-Schwarz in each output block, then the bounded multiplication operator norm and these ratio bounds, gives for either A_x or A_x^*:
    ||A_x ψ||² + ||A_x^* ψ||²
       ≤ C β^(2b) || P_x ψ||²,
where P_x is a fixed-degree product of (1+(1+j_e)/β) over its finitely many links e (enlarge degree if necessary). Here j_e is the positive electric spin multiplier; proof uses actual input-to-output block ratios, not an operator-norm bound on K^(-1). The same sort of polynomial controls products of finitely many A_x on fixed unions of supports.

The original midpoint thermal state nu(D)=Tr(X^N D)/Z has all fixed local spin moments with the required β powers. For completeness use the exact one-cut comparison from original_electric_spin_exponential_moments.md e51c0833e60f793290b59e3047ee3a8de7168916 (one-link thermal case H=1). For real s≥0 average the continued kernel k(g diag(e^(s/2),e^(-s/2)) g^-1 U) over g. Its spin-j eigenvalue is that of k times M_j(s)=(2j+1)^-1 Σ_{m=-j}^j e^(sm), by Schur averaging. Uniform |k_s(U)|/k(U)≤exp(β(cosh(s/2)−1)), since SU(2) Tr(U)/2∈[-1,1]. All character series are absolutely convergent for fixed s by factorial Taylor tensor-power bound (spin ≤n/2 in n-th power). Truncating the positive multiplier and passing by monotone trace plus uniform modified-kernel convergence inserts exactly one electric complement at that vacant midpoint cut. The original signed normalized gauge functional has TV≤1+sp by R78; thus nu(M_j(s))≤(1+sp) exp(β(cosh(s/2)−1)). As M_j(s)≥(1/4)e^(sj/2), choose s=β^-1/2 for β≥1, so nu[(1+j_e)^m]≤C_m β^(m/2) for every fixed m. Hölder for finite products of commuting spin labels gives nu(P_x²)≤C, uniformly volume. No claim of independence of spins or a transfer-energy gap. This local estimate holds at every axis by original all-AP transfer.

For clarity about domains: all local spin-weight polynomial moments are finite at fixed cutoff, and K^(1/2) maps into every such weighted domain by its factorial electric eigenvalue decay (finite spatial volume). The relative identity (2) is first checked on the invariant finite electric core including full finite Fock. For v arbitrary, approximate v by the finite representation projections, note K^(1/2) v converges in all weighted domains, and use estimates on A_x and products to pass the form identity
    <v,[f,[f,K]] v>=<K^(1/2)v,R_f K^(1/2)v>.
For every positive eigenvalue λ_i of T, x_i=Y^* t_i/sqrt(λ_i) form an orthonormal corresponding eigenbasis for nonzero X. Since K^(1/2) M t_i=sqrt(λ_i) x_i, the above yields exactly
    Tr(T^(N−1) M[f,[f,K]]M)/Z = nu(R_f).
Trace/domain summation justified by local weighted moment bounds, finite spatial volume and finite profile f (even before the uniform bound); null eigenvalues contribute zero since N≥2. Thus no hidden inverse acting on unproved domains.

Dropping the nonpositive term in (2), using form Cauchy–Schwarz for each of the finitely overlapping support commutators, and the just-proved relative norms yields
    nu(R_f) ≤ 2 Σ_(x,y overlap) |φ_x φ_y| |nu([B_x,C_y])|
             ≤ C β^(2b) Σ_x |φ_x|².                            (3)
Indeed |nu([B_x,C_y])|≤2 sqrt(nu(B_x^*B_x) nu(C_y^*C_y))≤C β^(2b), and overlap incidence uniformly finite; use 2|φ_x φ_y|≤φ_x²+φ_y². No gauge measure convexity, independent links, uniform spin cutoff in operator norm or pointwise Pfaffian positivity is used. This is a physical transfer thermal form upper bound with actual Fock and Gauss; f can be any fixed local real gauge-invariant slice mark of the stated class. Combining (1),(3):

    0≤ c_hat(u) ≤ C_c β^(2b) ||φ||²,  uniformly all hard clocks and all spatial profiles.   (4)

## 3. Actual original magnetic stress hard-plane consequence

For axis i clock, purely magnetic pieces of the unmodified E14 gauge tensor (19) of R111's common-cell S are beta/4 times fixed-degree gauge-invariant products F_{jr}^a F_{br}^a for j,r,b transverse, including the purely spatial part of the diagonal trace subtraction (ρ,σ transverse). These are local polynomials in spatial links on a slice, including clover transports or inverse links; no temporal plaquette or temporal link. Their all-field bound is O(β), hence b=1. Each anchor on the spatially centered cell averages finitely many equivalent slice polynomials. Temporal averaging H_i adds translations by one clock and average, multiplying the Fourier symbol by a bounded phase polynomial, and does not invalidate (4) (or use a finite linear combination and Cauchy–Schwarz). The physical normalized real cosine/sine profile has l² norm O(1). Therefore the **same original magnetic component hard-plane covariance symbol** is uniformly O(β²) for every transverse momentum, not merely lattice L¹. In the soft transverse region |p|≤CW, W≥c/N, its lattice L¹ is O(W³ β²). R111 fixed hard-node coefficient differences O(W²) then pay the magnetic self hard-reference debris O(W⁵ β²) in lattice norm (O(W² β²) in unit physical transverse measure), including any fixed bounded transverse contractions with the original k^2,k^4 normalization. This removes the entire W^-3 transverse-volume loss for that sector (not yet the donor W^4 budget).

Keep the mixed magnetic with other complete stress pieces: the actual finite covariance matrix of the original compatible source marks is PSD after the same constant polyβ Fourier shift as R112, because the compressed first-mark covariance is PSD and the direct trace local envelope is absolutely summable polyβ. For magnetic vs other stress components, the normalized hard lattice L¹ cross by Cauchy-Schwarz is ≤ [O(W³ polyβ) × O(polyβ)]^(1/2)=W^(3/2) polyβ before interpolation, hence O(W^(7/2) polyβ) after. Constants (or contact shifts) at these soft bins cost only O(W³ polyβ). Can combine other-piece variance improvements if independently proved, but not needed. Actual electric-temporal clover terms, fermionic stress, and Haar terms with temporal plaquette reads are NOT single-slice scalar multipliers; (2) does not extend to them by this proof. In particular no substitution of a magnetic-only tensor into the full R111 signed Ward lock. This is a genuine moving-momentum normalization improvement in a named subspace of the unchanged original stress, not full physical stress/rotation proof or D06 closure.
