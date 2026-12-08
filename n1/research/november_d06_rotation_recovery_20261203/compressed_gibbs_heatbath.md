# Range-compressed original log action and a paid fast heat-bath scalar sector

Issue #300 D06 / PR #303, Wilson–Majorana only, human Renko6626. Input PR #303 `307638d374dce9661cde67ab2d735fff1b53f254` ([tag-free original Gibbs source generator](tag_free_log_gibbs.md), [near angular window](near_angular_window.md)). Native Dot root / Astra fresh_scope_audit derivation; separate mathematical and finite algebra review. No Codex.

This is an actual positive finite-range representative of the original signed law with improved complete read range, including its full fixed-order compatible commuting source derivatives. It also pays an entire fast **auxiliary heat-bath relaxation** sector in the physical scalar angular defect at common selected subpole mass. It is not a physical Hamiltonian, a mixing theorem, a tuned critical hierarchy or D06 closure.

## 1. Compressed entire weighted log action, not a pointwise inverse

Keep the original AP Wilson–Majorana law and native no-mark gap/comass of PR53 `548321c0d44bf166c895ad11d69bf25978425a54`, `wilson/signed_window/critical_mass_subpole_signed_chessboard.md` blob `f2f17d338387bba7ef075c905fcffe116fae9151`, Eq(1)–(5) and paired-singular-value complementary comass as in the input §1. In particular beta=4 log N/K, V=N^4, -b/beta≤m≤0 with fixed b strictly subpole, u=c/beta, G good, original signed Z>0; on G p>0 and s_min(D)≥u, and the clipped comass M=∏_j max(s_j,u) obeys ∫_{G^c}e^(-beta E) M≤Z exp(-c beta²). Use B>||D|| with a fixed margin, Q=D†D, T=I-Q/B², K_T=2T-I. The names K (calendar constant) and K_T (operator) are distinct. On every real field 0≤T≤I and K_T is a selfadjoint contraction of range two.

Change the intermediate Taylor degree to d=ceil(beta³ log beta), and take r=ceil(C beta² log beta) with fixed C>0. Here beta large and r<d. The same monotone L_d(t)=log B²−Σ_{j=1}^d (1−t/B²)^j/j as in the input has good log tail ≤C beta² exp(-c d/beta²). Everywhere L_d(t)≤log max(t,u²)+that error, including singular fields; (1)–(7) of the input now give positive p_d with normalized signed variation error O(exp(-c beta log beta)), since V=exp(K beta). The bad comass price stays exp(-c beta²). All fixed polynomial prices in N,a^-1 are paid on the stated logarithmic calendars.

For the Chebyshev polynomials C_k of the first kind, C_k(cos θ)=cos(kθ). The binomial identity
```
((1+x)/2)^j = sum_{k=0}^j w_{jk} C_k(x),
w_{j0}=4^-j binom(2j,j),
w_{jk}=2·4^-j binom(2j,j+k), k>0
```
follows from cos^(2j)(θ/2) by pairing its Fourier frequencies. In particular weights are nonnegative and sum to 1 (law of the absolute displacement of a centered Bin(2j,1/2)). Each C_k(K_T) has norm≤1 by the spectral theorem and complete hopping range≤2k. Define b_k=Σ_{j=max(1,k)}^d w_{jk}/j and
```
F_r= (1/4) Tr[log B² I − sum_{k=0}^r b_k C_k(K_T)],
p_r=exp F_r.
```
This is a polynomial trace followed by a strictly positive exponential, not a claim of monotonicity of the compressed polynomial or absolute summability of individual hopping words. Uniform all-field norm error of the truncated matrix polynomial is bounded by the discarded nonnegative binomial weight:
```
sum_{j=1}^d (1/j) Pr(|Bin(2j,1/2)−j|>r)
 ≤ 2 H_d exp(−r²/d).
```
For example the tail bound follows by Markov's exponential inequality for sums of 2j independent centered ±1/2 variables, using cosh(t/2)≤exp(t²/8) then optimizing t. Thus |log(p_r/p_d)|≤6 V H_d exp(-r²/d) (dimension 12V), superpolynomial. After normalizing with exp(-beta E), the actual positive law μ_r differs from both the original signed ω and positive lift by O(exp(-c beta log beta)) in total variation norm. The trace splits into site densities, real, gauge invariant, norm O(1+H_d)=O(log beta), and polynomial closed-word complete read radius 2r+O(1). No winding for late N, so exact equality for all real spin seams, translations and the proper hypercube/reflections. All grouped real gauge-direction jets have bounds O_k(r^k log beta) by the finite-frequency argument of the input; complex gauge-direction tube O(1/r), not a fixed tube. This replaces the input's beta^4 range by O(beta² log beta). For a specified polynomial price one can choose d~C_p beta³ and r~C'_p beta²; the common logarithmic enlargement pays *all fixed* polynomial prices simultaneously.

## 2. Same complete fixed-order compatible source jets

For real affine compatible independent source variables w, with coefficient matrices of polynomial operator norm, take an inverse-polynomial real cube |w_i|≤h ensuring ||D_aff(w)||<B. Use Q(w)=(gamma5 D_aff(w) gamma5) D_aff(w), the algebraic extension, equal to D_aff†D_aff on the real cube. The trace difference E(w)=F_r(w)−(1/4)Tr L_d(Q(w)) is a real polynomial of degree ≤2d in each coordinate, with uniform sup ≤6V H_d exp(-r²/d) on the cube for **all** underlying fields. Iterated univariate polynomial Markov inequality (on [-h,h]) bounds each fixed derivative at zero by (C d²/h)^k times this sup. This is superpolynomial. The same inequality on the uncompressed trace itself gives polynomial bounds for its fixed derivatives. Finite product/chain rule for the exponent shows
```
|∂^α(p_r−p_d)(0)| ≤ p_d(0) O_α(exp(-c beta log beta))
```
after reducing c to absorb the fixed polynomial prices. No rare-field inverse or large complex-radius positivity. Integrate with any bounded-polynomial gauge multiplier, with fixed multiplier derivatives if source-dependent, and use input's native p_d(0) domination and exact quotient recursion. For the changed intermediate Taylor degree d, all the input's source-Cauchy proof steps still hold with δ_N≤c/(V d b_N) and good tail O(V beta² exp(-c d/beta²)); the original complex Pfaffian branch argument is unchanged. These estimates transfer every fixed-degree compatible commuting normalized derivative with its own denominator.

For nonlinear holomorphic compatible D(z) from input §4, and fixed multiindex α, take its exact nonconstant Taylor jets A_ν=(∂^ν D)(0)/ν! for 0<ν≤α componentwise. These finitely many matrices have polynomial norms by the stipulated holomorphic-domain bounds and Cauchy, and satisfy the same real-linear Majorana skew and gamma5 Hermiticity identities by differentiating along real variables. Apply the affine result to independent real labels w_ν, D_aff=D(0)+Σ w_ν A_ν. Substitute w_ν=z^ν; the coefficient at z^α of any analytic composition is unchanged by dropping the terms in the ideal generated by z_i^(α_i+1). This finite jet substitution also holds for p_r,p_d and all lower derivatives needed by normalization. Thus the full prior family is preserved, not just affine mass pairs. No claim about finite amplitude extensive sources, odd Grassmann generators or noncompatible source matrices.

For the literal additive local scalar mass define q_{r,x}=∂_{z_x}F_r at zero; it is a real, gauge-invariant closed-word local mark with complete read radius O(r) about x. The same pointwise derivative difference bound above applies to F_r−F_d directly. The intermediate q_d has uniform O(sqrt(d)) bound by s L'_d(s²)≤sqrt(d)/B, and agrees with the original inverse on G up to superpoly. Thus ||q_{r,x}||∞≤C beta² eventually and the former qpoly pair covariance differs uniformly per pair from C_r(h)=Cov_{μ_r}(q_{r,x},q_{r,x+h}) by superpoly. This includes the selected common masses or an average of the individual covariances (not of a mass-mixture law); origin/source contacts remain the complete input's. By [near_angular_window.md](near_angular_window.md) and [mass_selected_variance.md](mass_selected_variance.md), the nonnegative DFT of C_r satisfies sup_k Ĉ_r(k)≤M_N=C beta^(15/16) (increase C to absorb superpoly total). The complete H3 two-mass physical angular defect, after direct loop/diagonal contact and anchor cubature, is a^-2 Σ_h C_r(h) ψ(ah)+O(a² beta^8)+superpoly. On the joint box a=(36·3^n)^−1,N=36·3^(2n) or fixed P=Na on the compatible calendar, all these comparisons absorb finite polynomial volume factors. Fixed guarded compact smooth F, ψ(z)=∫[F(x,x+z)−F(x,x+Q_rot^-1 z)] dx, proper-hypercubic average always used. Its jets through order 3 vanish as in the cited result.

## 3. Actual finite-speed relaxation on this same positive law

This section uses *only* the auxiliary conditional-update dynamics of μ_r, not the positive physical transfer matrix or a claimed gap. Let E be the finite set of stored oriented gauge links, with one independent Haar coordinate per link. For each e, P_e is conditional expectation given all links other than e. It is an orthogonal projection on L²(μ_r) with positive Markov kernel, and H=Σ_e(I−P_e) is bounded, selfadjoint and nonnegative. The rate-one independent per-link heat-bath update process has semigroup S_s=e^(−sH): at each clock sample the exact conditional law for that link given its neighbors. Conditional density is everywhere strictly positive and smooth, so the conditional kernel can be defined for every exterior. Only neighbors in a symmetric link graph of spatial radius ≤c_0 r can affect it, by the finite-range action (increase c_0 to account for anchor and endpoint offsets). Take graph degree upper bound Δ=C_0(1+r)^4≥1. The graph and sum H respect translations and proper hypercubic transformations. P_e fixes a function independent of coordinate e, exactly.

For any bounded cylinder F supported on link set A, compare the full process with a process that freezes all sites outside the graph-distance-L neighborhood of A to arbitrary fixed values and evolves sites inside with the same clocks. Use shared uniform random variables to sample each conditional law identically whenever the neighbor configurations agree (measurable common sampler exists on the compact metrizable link). For identical initial states inside, a discrepancy at the final A requires a backward chain of at least L ordered update events along neighboring links in the graph, starting from A. For each ordered length-L vertex path, the expected count of strictly time-ordered clock tuples by time s is s^L/L! by Poisson factorial moments, also for a revisited vertex (events in a tuple have distinct times). There are at most |A| Δ^L paths (enlarge Δ for convention/stays); union bound gives
```
||S_s F−S_s^(A,L) F||∞
 ≤ 2||F||∞ |A| Δ^L s^L/L!
 ≤ 2||F||∞ |A| (e Δ s/L)^L .
```
The truncated reader on the right is a function only of initial links in the frozen neighborhood. This is locality of a finite-time reader, with no uniform conditional sensitivity or actual mixing assumption, valid even if the neighboring conditional laws differ radically.

Let f_x=q_{r,x}−E_{μ_r}q_{r,x}, A_x its read set, |A_x|≤C r^4. For C_r^s(h)=<f_0,S_s f_h>, derivative equals −Σ_{e∈A_0}< (I−P_e)f_0,(I−P_e)S_s f_h>. The other terms vanish. If the spatial distance between 0 and h is ≥T, choose integer L=floor(T/(10 c_1 r)) with sufficiently large c_1 so that the graph L-neighborhood of A_h avoids A_0. The truncated reader is independent of coordinate e∈A_0; hence (I−P_e) annihilates it, even though P_e itself depends on exterior. Because ||I−P_e||_{∞→∞}≤2, the derivative is bounded by C ||f_0||∞ ||f_h||∞ |A_0||A_h|(e Δ s/L)^L. Integrate 0≤s≤2t with t=L/(8e Δ). Then e Δ s/L≤1/4, and
```
sup_{dist(0,h)≥T}|C_r(h)−<S_t f_0,S_t f_h>|
 ≤ C t beta^4 r^8 4^(-L).                         (1)
```
No absolute correlation decay of C_r or S_t f is used. Constants are uniform in the mass strip and compatible lattice geometry.

## 4. A whole physical fast sector is paid, and the slow sector has a quantitative rate scale

Choose any fixed η>0 and T=floor(a^-1/2 beta^(-15/64−η)) from the actual near angular estimate. Then T≫all fixed powers of beta, 2T<N/2, aT→0. Take L,t as above, t of order T/r^5 up to constants (using Δ as the chosen upper bound of order r^4). In particular t grows much faster than any fixed power of beta. For dist≥T the right side of (1) is superpoly; multiplying by N^4, a^-2 and bounded compact test cost remains so.

H commutes with translations, and S_t selfadjoint. Define the scalar high-pass covariance C_fast(h)=<f_0,(I−S_(2t))f_h>. If f̂_k=V^-1/2 Σ_x exp(−2πik·x/N) f_x, then
```
0 ≤ Ĉ_fast(k)=<f̂_k,(I−S_(2t)) f̂_k> ≤ ||f̂_k||² = Ĉ_r(k) ≤ M_N .
```
Here complex inner product uses the usual conjugate first argument, and Fourier sign is immaterial because the covariance is real symmetric. This is genuine positive definiteness and the *same* selected mass bound, not an estimate of absolute real-space covariance. Both C_fast and C_r inherit exact B4 symmetry. For the radial smooth cutoff χ(h/T), equal one inside fine Euclidean radius T and zero above 2T, use c_1 large enough to convert that Euclidean distance to the graph separation above. The test χ(h/T)ψ_bar(ah) has normalized Fourier ℓ1≤C_F(aT)^4 by the cited near angular result (uniform compact smooth norms after fourth-order Taylor and rescaling). Its angular price therefore obeys
```
|a^-2 sum_h C_fast(h) χ(h/T) ψ_bar(ah)|
 ≤ C_F a² T⁴ M_N = O_F(beta^(-4η)).
```
The complementary cutoff is covered by (1). Thus the entire **actual** fast relaxation contribution to the physical angular pairing vanishes, even though the unfiltered variance of physically normalized marks has the prior two-power deficit.

More explicitly let Π=1_[0,Λ](H) with Λ=beta²/t, and f_x^slow=S_t Π f_x. The spectral theorem gives the omitted part of <S_t f̂_k,S_t f̂_k> at λ>Λ bounded by exp(-2beta²) M_N; its full angular pairing is superpoly by exact Fourier inversion or crude polynomial-size summation. With C_slow(h)=<f_0^slow,f_h^slow>, the original complete H3 two-mass defect on this selected history is
```
a^-2 sum_h C_slow(h) ψ_bar(ah)
  + O_F(a² beta^8 + beta^(-4η)) + O(a^s) for every fixed s.    (2)
```
The constants and choice of t need no rotation-specific adjustment. The surviving auxiliary relaxation band is λ≤Λ=O(a^(1/2) beta^(15/64+η+2) r^5), tending to zero. In particular for each Fourier source,
```
sum_e ||(I−P_e) f̂_k^slow||²
 = <f̂_k^slow,H f̂_k^slow> ≤ Λ ||f̂_k^slow||² ≤ Λ M_N .
```
Weighted low modes here include S_t; dropping that weight is not justified by this argument. This identifies a source-specific near-harmonic variational target in the actual same positive law. It does not identify auxiliary eigenvalues with physical energies, prove that these low spectral weights are small, or rule out spatially anisotropic slow modes. The paired low sector in (2) remains unpaid. One sufficient additional input, stronger than necessary, is a uniform bound M_slow=o(a²) on its Fourier weights, since the full fixed smooth angular test has bounded Fourier ℓ1; an anisotropic signed annular bound would be weaker. No gap conclusion from local update positivity.

## 5. Relation to the November priced path and the remaining bound

Audit of donor PR #268 at `6d3fcc7106d48957898deb1c358cdfe5d1e41c01` vs `990d0184de6a40891aab371d4482df60fff88fbf`: only overlap files `overlap_physical_gates_20261205/b02_native_uniform_massless_profile_return_1512.md` blob `415b50285ad411763deff73789714d55af3b4098` and `overlap_physical_gates_20261205/x3_native_ambient_truncated_sign_1542.md` blob `82b673d6cc827f9374afe1262aa611701225fbbd`; neither is an actual Wilson scalar supplier. The pinned November QCD `yang-mills-group/OpenAI-QCD-20261104@53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7`, `proof/YM/AnalyticBridge/RELATIVE_LOGDET_TRACE/Series.lean` (blob `c8685f11c286b82fca75a4ed6041daae4240d57d`, Priced.chains), `Alphabet.lean` (blob `ac5e66ca8081a51c4a1f4ad8db9c6dac150e2d74`, labeled), `Papyrus.lean` (blob `2e71bcf7b9335c21d711b7f11c237c0f675bafff`, annotated_log/base) require assembled local-window resolvent defects with a weighted absolute Schur contraction. Our operator-norm compression does not instantiate that path hypothesis.

In fact there is a precise flat starting obstacle to pricing **literal bare T** this way. At identity links each spin/color block of Q is scalar in Fourier:
```
Q(p)=(m+4)^2+4−2(m+4) sum_i cos p_i + 2 sum_(i<j) cos p_i cos p_j .
```
For sufficiently late N (no path coincidences) and B>m+8 with m>-1, T=I−Q/B² has positive diagonal 1−[(m+4)^2+4]/B², eight nearest absolute weights (m+4)/B², and 24 mixed two-direction diagonal absolute weights 1/(2B²). AP seam signs do not change these absolute weights. Thus the absolute row sum equals 1+(24−m²)/B²>1 in the strict strip. For any positive finite diagonal weight w, at a minimum-weight row (|T|w)_x/w_x is at least this row sum, so no positive diagonal site weight produces a scalar weighted Schur row bound <1 for this literal kernel. This only rules out the naive direct bare-T walk price, not the November differently grouped/lifted assembled windows. Chebyshev cancellations are essential to our result.

Independent research lane astra_measure also checked the boundary-pressure idea on the actual positive original representative: dropping crossing terms from an R-block changes its held-exterior log pressure by O((beta+r log beta)R³) uniformly in exterior real fields, using bounded local terms. However even for sources completely inside the block (crossing terms themselves source-independent), the mixed derivative of this pressure difference is the *normalized conditional connected source response*, not zero. Convex secants from an area price give at best a much weaker boundary-average control and cannot pay the physical angular price; do not replace an actual mixed-source estimate by differentiation of the surface bound.

Next: prove quantitative smallness or angular cancellation of the actual slow, nearly heat-bath-harmonic even scalar sector, preferably via true source-weighted block/retained estimates or the November assembled-window contraction and subsequent physical Ward control. No tuned trajectory, arbitrary graded hierarchy, common D10 limit, score update, or G entry is asserted. 

