# Source-specific Gaussian block Poisson benchmark and actual boundary-response target

Issue #300 (D06) / PR #303, original Wilson–Majorana scope, human Renko6626, input `76c765faf183f5649ffb6f08e07e45f43e13ce94`, [parallel block Poisson](parallel_block_poisson.md), [compressed Gibbs generator](compressed_gibbs_heatbath.md). Native Dot root analytic lead, independent Astra source and analytic lanes. No Codex. The reference calculation below uses the **actual local mass-score Hessian** at flat links, but a separate finite Gaussian law. It is neither a comparison of interacting measures nor a physical transfer-Hamiltonian result.

## 1. Actual source Hessian has two low-momentum zeros

Use the R78 positive compressed trace-log law μ_r, scalar q_(r,x)=∂_(m_x)F_r, with r~β² logβ, complete reads of radius Cr, common strict-subpole mass, original adjoint Wilson transport and AP seam. Retain all field variables in q before taking its real exponential-coordinate Hessian H_x at identity. q is a real adjoint gauge-invariant local polynomial of path frequency O(r) (mass differentiating the trace polynomial does not increase the path length), sup O(β²) as in R78. Every flat first link derivative vanishes by global color conjugation. For real tangent arrays v,w with max link norms ≤1, the grouped mixed second derivative is bounded by Cβ²r²: the finite exponential-polynomial closed-word expression in two left group shifts has real frequencies O(r) separately in each variable, bounded sup O(β²) on real coordinates, complex growth bounded by exp(Cr(|Im z|+|Im z'|)), and Cauchy at radius c/r gives the estimate. The sequential shifts and ordinary exponential-chart mixed Hessian agree at flat because its first derivative vanishes. Thus
```
|H_x[v,w]| ≤ C β²r² ||v||_∞ ||w||_∞.
```
This uses no absolute walk coefficient estimate. Gauge invariance gives H_x[dη,w]=0 for every periodic infinitesimal gauge parameter η, by differentiating d q(V_η)=0 and using flat stationarity. At sufficiently large cutoff the complete read is contractible. A periodic cutoff affine η with slope one in any specified direction/color has constant gradient on all complete reads (including endpoints), so H_x annihilates a constant array in any single link direction/color, regardless of its values outside the reads. By symmetry it annihilates that array in either slot. This is an exact local statement, not a flat spectral gap claim or global toron hypothesis.

Let ℓ(p)=N^(-2)+4Σ_j sin²(p_j/2) on the N-periodic momentum torus. In H_0 evaluated on unnormalized complex plane waves of momentum p and q, each supported on a specified direction/color, subtract the corresponding constant arrays. The difference max norm on the read box is ≤ Cr sqrt(ℓ(p)), by telescoping the phase from the anchor; split real and imaginary parts for the grouped Hessian bound. It follows that the ordinary, *unnormalized* two-momentum coefficient of the actual Hessian satisfies
```
|h_(i,j)(p,q)| ≤ C β² r^4 sqrt(ℓ(p)ℓ(q)),          (1)
```
where i,j range over twelve real direction/color components. H_x is the translate of H_0, with AP seam signs movable and all words contractible as in R78. No actual-field Gaussian expansion in probability is used.

## 2. Reference Gaussian, exact conditional block projections, and the inverse norm

Define a separate reference probability law ν on real periodic tangent arrays X (twelve independent components) with centered covariance β^(-1)L^(-1), L=-Δ+N^(-2) acting componentwise. This is the free gauge-fixed Maxwell/Feynman-gauge quadratic reference with a finite-volume IR regulator, not a compact SU(2) measure, not the actual Pfaffian Hessian, and not a gauge-fixing theorem. Its local nearest-neighbor precision has eigenvalues ℓ(p)∈[N^(-2),17]. Whiten by X=β^(-1/2)L^(-1/2)ξ with ξ standard real Gaussian.

Use the same finite translation/proper-hypercubic-averaged disjoint active block family of side b as R79, initially b~r, gap ≥2b in every separated pair (the floor remainder can only enlarge a gap). Treat active coordinates I_g including their link components. Under signed link permutations the stored origins can shift by one unit, but in each component the active sets still are separate translated/reflected cubes; their fraction is bounded below and their Dirichlet precision is block diagonal. Write J_g for coordinate injection of I_g. The actual Gaussian innovation covariance in X is β^(-1) D_g, where
```
D_g = J_g (J_g^* L J_g)^(-1) J_g^*,   R_g = L^(1/2) D_g L^(1/2).
```
Indeed complete the square in the Gaussian precision at fixed exterior; R_g is the orthogonal projection onto innovations in whitened first chaos (`R_g²=R_g` by the displayed inverse), and the first-chaos conditional expectation is I-R_g. The one-dimensional telescoping Dirichlet inequality on a length-b interval with zero endpoint, summed over the other coordinates and each separated cube, gives λ_min of J_g^* L J_g ≥ c/b². Since its largest eigenvalue is ≤17, we have
```
(1/17) J_g J_g^* ≤ D_g ≤ C b² I.
```
Translation averaging gives E_g J_g J_g^*≥ c I for b≥Cr and N≫ b. Hence A_1=E_g R_g≥ c L. A_1 commutes with translations; L has scalar Fourier symbol in all component indices, so A_1 commutes with L even if some components have different first-chaos eigenvalues.

Conditional expectation of a centered Wick quadratic is the Wick tensor of the linear conditional projection. This follows from the exact conditional Gaussian generating function of :exp(t·ξ): (the projected exponential has its own variance subtraction). Thus on the symmetric second chaos with norm sqrt(2) times symmetric tensor Hilbert norm, the very same reference block generator is
```
A_2 = E_g [I-(I-R_g)⊗(I-R_g)]
    = B-C,   B=A_1⊗I+I⊗A_1,   C=E_g R_g⊗R_g.
```
For each orthogonal projection R, 0≤R⊗R≤(R⊗I+I⊗R)/2 by its eigenvalues 0,1. Consequently B/2≤ A_2≤ B. **This alone does not compare the squared inverse norms**, because B need not commute with C. A further actual Gaussian Dirichlet factorization pays that issue.

Put S=L⊗I+I⊗L and M=(L⊗L)^(1/2). B≥cS and B commutes with both L factors. Moreover C=M E_g(D_g⊗D_g) M with middle norm ≤Cb^4. On every pair of Fourier momenta, B≥c(ℓ(p)+ℓ(q))I, M=sqrt(ℓ(p)ℓ(q))I. The scalar inequalities sqrt(xy)/(x+y)≤1/2 and xy/(x+y)≤max(x,y)/2 for x,y>0 imply
```
||B^(-1) M|| ≤ C,   ||M B^(-1/2)|| ≤ C,
||B^(-1) C B^(-1/2)|| ≤ C b^4.                    (2)
```
For any second-chaos tensor F set u=A_2^(-1)F, well defined at finite N on the strictly positive B block. Coercivity A_2≥ B/2 and Cauchy in the B-weighted norm give ||B^(1/2)u||≤2||B^(-1/2)F||. From u=B^(-1)F+B^(-1)C u and (2),
```
||A_2^(-1)F|| ≤ ||B^(-1)F|| + C b^4 ||B^(-1/2)F||
              ≤ C (||S^(-1)F||+b^4||S^(-1/2)F||). (3)
```
The last step holds because B and S commute. We did not square the noncommuting inverse order inequality. Constants here are independent of N,β,b. This is a true single Poisson inverse norm on the Gaussian reference, using the actual parallel resampling family, not just the continuous heat generator.

## 3. Four-dimensional inverse price of the actual flat quadratic mass mark

Define Q_x(X)=(H_x[X,X]-E_ν H_x[X,X])/2 (the quadratic flat Taylor coefficient, centered in the reference). In the whitened second chaos let F_k be the tensor of V^(-1/2)Σ_x exp(-ik·x) Q_x, V=N⁴. Each component at p+q=k has coefficient β^(-1)/(2 sqrt(V)) times h_(i,j)(p,q)/sqrt(ℓ(p)ℓ(q)), up to Fourier sign conventions; other momentum pairs vanish by translation summation. Formula (1) gives |F_k(p,q;i,j)|≤ Cβ r^4/sqrt(V). Complexification of the finite real Hilbert spaces is harmless. For s=1/2,1,
```
||S^(-s)F_k||² ≤ C β² r^8 V^(-1) Σ_p [ℓ(p)+ℓ(k-p)]^(-2s)
                 ≤ C β² r^8 V^(-1) Σ_p ℓ(p)^(-2s).
```
Represent p by integer coordinates n_j with |n_j|≤N/2. Then ℓ(p)≥c(1+|n|²)/N². Counting integer max-norm shells gives at most C(j+1)^3 entries for shell j; for exponent 2s=2 the normalized sum is O(1+log N), including n=0, while for exponent 2s=1 it is O(1). Consequently (3) yields
```
sup_k ||A_G^(-1) Qhat_k||² ≤ C β² r^8 (1+log N+b^8), (4)
```
with the Gaussian block generator A_G and the L² Wick normalization. Set b~r~β²logβ, log N=Kβ/4; (4) is polynomial in β. Thus the first-order global Poisson requirement R79 §4 is achievable for this **specific quadratic linearization in a separate law**, including the dangerous low momentum in dimension four. A_2≥B/2 was not sufficient to obtain (4); (2) supplies the missing operator norm. At fixed b the B^-1 momentum sum is logarithmic, not a negative physical power of a. This does not supply a lower bound; a particular Hessian may cancel further.

## 4. Actual non-Gaussian conditional mean and precise boundary response

Return to original positive μ_r (not ν). Use each R79 block family with b≫ r and central guarded anchors of depth cb, e.g. remove outer quarter of each cube so both complete source reads and boundary-force reads are separated for large b. Guard coverage θ≥c, by translations. With f_x=q_(r,x)-E_μ q_(r,x), write
```
R_x=E_g 1_(x in S_g)(f_x-P_g f_x),
B_x=E_g 1_(x in S_g) P_g f_x,     θ f_x=R_x+B_x.
```
These have mean zero and reads radius Cb. For fixed g contributing to R_x the term is centered conditional on the complement of the single block containing all its reads (the other active cubes integrate independently). For d(x,y)>Cb, increasing C to include both read radii, R_y and B_y are measurable on that complement for every g. Hence both cross terms with R_x vanish exactly, and similarly R_y paired with B_x. Thus
```
C_μ(y-x)=θ^(-2) Cov_μ(B_x,B_y),   d(x,y)>Cb.          (5)
```
This does not require any positivity or norm bound for the individual fast remainder. Use the original covariance for the near angular piece; it need not be estimated by (5).

Let P_B denote the true conditional expectation in one such block, with all outside links held. For e in the exterior interaction collar of width Cr, a left unit link derivative X_e differentiates a finite positive-densitized integral on the compact active group variables. Because x is guarded, X_e f_x=0; logarithmic quotient differentiation gives
```
X_e P_B f_x=Cov_B(f_x, X_e[-β E+F_r]).                   (6)
```
The second mark is the actual Wilson plus compressed Pfaffian boundary force. Its all-exterior sup is polynomial in β: six incident Wilson plaquettes give O(β), while a unit link derivative D'_e has rank≤8, norm O(1) (original adjoint spin rank as in R79), hence Q'_e for Q=D^*D rank≤16 and norm O(1). Write F_r=Tr P(Q)/4 with scalar polynomial degree≤r, real interval sup O(log d+1) from the nonnegative Chebyshev coefficient sum, d~β³logβ. Markov polynomial derivative inequality on [0,B_D²] gives ||P'||_∞≤ C r²(log d+1). The exact trace formula Tr P'(Q) Q'_e (finite polynomial cyclicity) is bounded by rank times the corresponding norms. This is independent of held exterior. It only gives a polynomial bound on (6) via Cauchy, not decay with b.

A **sufficient new actual supplier** would be a uniform bound on that particular conditional mixed mass-score/boundary-force covariance, |(6)|≤ poly(β) b^(-p) for some p>6, all held exteriors and all unit directions e, centered anchors, same common selected mass. There are O(r b³) collar links. Join any two collar configurations by single-link paths of length at most π per link in the unit sphere metric; no reads beyond the collar, and (6) bounds their oscillation by poly(β)b^(3-p). Since P_B f_x has whole-law mean zero, its sup is bounded by this oscillation. This applies also after averaging to B_x. Thus (5), with b chosen proportional to an annulus radius R so the separated criterion holds, would give |C_μ(h)|≤ poly(β) R^(6-2p) for R≤d(0,h)≤2R. The old near piece T~a^(-1/2)β^(-15/64-η) is paid using M and the fourth-jet test; far shells have O(R⁴) lattice points and |ψ_bar(ah)|≤ C_F(aR)^4. Their physical prices are
```
C_F a² poly(β) R^(14-2p).
```
If 6<p<7, the outer R=O(a^-1) controls the sum, O(a^(2p-12)poly(β)); if p=7 each shell costs O(a²poly(β)); if p>7 the first far shell suffices. All go to zero. For the joint grown volume only fixed guarded physical compact supports are used, with R≤O(a^-1)≪ N. The same argument at fixed period uses blocks small enough for the periodic gaps; b can be a fixed small fraction of R. No claim that the mixed response estimate has been proved. An integrated conditional mean variance estimate O(poly(β)b^(-6-η)) would also suffice in (5) by Cauchy. Worst-exterior decay is only a sufficient stronger target, not a required D06 hypothesis.

## 5. Transfer boundary and source audit

The linearization (1) is exact for the actual source. Equations (2)-(4) apply exclusively to the reference Gaussian conditional operator and quadratic mark. They do not control the nonlinear Wilson Gibbs probability, actual conditional innovation, higher source Taylor terms, gauge chart/Gribov or topological sectors, or actual slowly varying modes. In particular we cannot compare A_μ^(-2) with A_G^(-2) using only conditional Poincaré or a quadratic-form comparison. Neither weak fixed-volume tangent convergence nor a local small-plaquette expectation controls the operator or source difference at the physical angular price. Equation (5)-(6) is exact for the actual μ_r, whose signed-source replacement is R78; its decay supplier remains missing. The new reference theorem identifies a feasible low-mode price and the actual boundary-response target, not an advance in the physical D06 score. Scope remains strict subpole (not tuned whole graded D10 hierarchy).

Live main `2dfa7aa14f60c34d65ca5c51d4eab31b473c1919`, D06 0.5/1, Wilson map 51.58; Issue300/PR303 unchanged with no comments. Donor PR268 inspected `ad85e8a0aa6f307c1ad9f984f2318245c927ed5d` vs `79a9031ebaafde316c7949fe6c1dc71c74a3a551`, new files under overlap_physical_gates_20261205: b02_native_mass_count_exchange_1742.md blob `3c67918c27d3c168a5b111c6150eced74dd6e0f8` uses nonnegative Ginsparg-Wilson quartet coefficients/conditional count (not original additive signed mass); b02_native_signed_mass_transport_1742.md blob `7436a820ea60fd58f4ca180b0e0806f3eb18b215` heavy overlap signed spectral-shift mass transport needing integrated low sensitivity; x3_native_weak_energy_box_probability_1712.md blob `7d7eb8603dee66b250faaf2534b14bebce5e2c79` covariant local overlap Dirichlet comparability/regular cubic only at weak energy. None provides (6) in the actual Wilson law. The pinned QCD assembled weighted logdet contraction and all-derivative Ward supplier likewise are not proved by the Gaussian reference. No new G entry, score, owner or alternative-route change.

Next investigate actual conditioned boundary response or a controlled source-weighted transfer of the Poisson calculation to the nonlinear compact original law, not another auxiliary filter. Preserve all source/contact/tuning requirements.

