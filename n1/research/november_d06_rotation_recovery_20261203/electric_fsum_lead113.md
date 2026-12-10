# R113 independent proposed continuation: relative site Cholesky f-sum for actual midpoint electric Casimir

D06 Issue #300 / PR #303, original Wilson–Majorana, input 253b357b89ff41b7df4a652c2d87f695728e4300. Native Dot independent frontier analysis. **Analytic candidate only; needs fresh independent source/math review and strict Lean/exact checks before any publication.** On the same common original strict-subpole logarithmic calendar (R89/R78/R112 Kcal=1 overlap, even N, β≥1), the candidate gives a polynomial-in-β hard-clock covariance upper bound uniform over normalized spatial profiles of the original *one-cut midpoint electric Casimir*. It does not identify the whole temporal clover/electric stress with these one-cut sources, does not pay the donor W⁴ physical budget, and does not prove continuum D06/H3. It is not a new transfer or gauge-only approximation.

## 1. Exact original source, Cholesky placement, and common core

Use the original physical all-AP midpoint transfer X=K^(1/2) Csite K^(1/2), with Csite=v(U) Fκ(U) from R89 `axial_transfer_dyadic_decay.md` 96e4ef7fe389879ec7360f227d3af72d4ff88517 and `all_slab_majorana_transfer.md` e43f6139774cd87ca54f764fa8f9705667c8726c @026868f6d646f1f81d6fb867048f63acaa0fe013, Eqs.(4),(9),(11),(13),(14). The original spatial link gauge factor v is the product of the Wilson spatial plaquette weights and the positive full Majorana Fock block is, in its stated coherent C convention,

    Fκ = L (det B) Γ(2κ B^-1) L*,   L=exp[-c^T A c/(4κ)],
    B=I-κ Σ_(spatial i)(T_i+T_i*),
    A=iκ Σ_i (ε σ_i)(T_i-T_i*).

The underlying strict subpole masses have κ=(2(4+m))^-1 in a compact interval strictly inside (0,1/6) for sufficiently large β. Thus B and B^-1 uniformly bounded, and ρ=6κ≤ρ*<1; no endpoint κ=1/6 statement. Q=(2κ B^-1)^(1/2)>0. Set

    J=(v det B)^(1/2) L Γ(Q),       Csite=JJ*,
    Y=J* K^(1/2),        X=Y*Y,         T=YY*=J* K J.

T is the Cholesky-associated site placement, not a new original insertion law at sites. Both X and T are restricted to the physical Gauss invariant Hilbert space; all factors intertwine the exact gauge action because B,Q transform by the adjoint one-particle representation, A with its pair representation, and the coherent/Fock formulas are equivariant. Original ordinary AP trace Z=Tr X^N=Tr T^N>0. The nonzero spectra match by Y. At fixed finite spatial volume K is smoothing on the compact group because the one-link spin eigenvalues decay factorially, Csite,J,J^-1 are smooth multiplication matrices on the compact gauge configuration space (bounded and bounded inverse at fixed volume; we do NOT use a volume-uniform bound on J or J^-1). X is injective in the stipulated strict strip; all positive X/T eigenvectors are smooth, since X maps into every fixed Sobolev domain and Y produces the corresponding smooth T eigenvectors. All differential algebra below can first be performed on smooth functions (including the full finite Fock space), then restricted to smooth physical vectors. Individual link-generator derivatives need NOT preserve the physical space; this is essential in §3.

Write D_(e,a) for the Haar-skew-adjoint left derivatives on a stored positive spatial link e, a=1,2,3 in the usual normalization, and R_e=−Σ_a D_(e,a)² for its nonnegative electric Casimir, R_e=j_e(j_e+1). R_e commutes with both left/right gauge actions at its endpoints, with K, and with R_f on other links. The observable is `f_e=R_e/β` at a vacant original midpoint cut, as in `electric_physical_window_candidate.md` 38ea8529458fae6e7f9bcd2ca7d471bbfc1c0f83 (original one-link Casimir spectral formula). For any real spatial profile φ=(φ_e) of fixed finite link-direction roster put f=Σ_e φ_e f_e, centered by actual midpoint trace mean (a constant, immaterial in commutators). The full original source is the cut multiplier, not a derivative of a redefined transfer. Its same-cut square is the actual spectral second moment; separated cut readings correspond to original modified electric kernels as in that pinned note, not to a product of same-plaquette signed ratios at coincidence.

## 2. Local relative derivatives of the exact Gaussian/Fock Cholesky factor

For a link generator D=D_(e,a) define the relative matrix-valued multiplier

    G_(e,a)=J^-1 DJ.

The exact decomposition follows by differentiating the product J. Its scalar part is 1/2 D log v +1/2 Tr(B^-1 DB). Its Fock terms are (i) the annihilation-pair operator obtained from −c^T(DA)c/(4κ) by conjugation with Γ(Q), and (ii) dΓ(Q^-1 DQ). Indeed the even annihilator pairs commute with each other, so L^-1 DL is the derivative of the pair exponent. For any invertible Q, Γ is a finite-dimensional exterior-power representation of GL, giving Γ(Q)^-1 DΓ(Q)=dΓ(Q^-1 DQ), and Γ(Q)^-1 c Γ(Q) has linear coefficients Q (or its transpose according to index convention). Conjugated pair coefficients hence involve two copies of Q, not the operator norm of Γ(Q) itself. Each coefficient matrix has trace/nuclear norm uniformly bounded; the scalar determinant derivative is a trace of a fixed-rank supported derivative. A finite Fock one-body dΓ(M) has norm ≤||M||_1 and an annihilator pair c^T M c has norm ≤||M||_1, by a rank-one/SVD decomposition and CAR norms ||c(u)||≤||u||₂, with no Fock dimension price. The gauge logarithmic derivative is a fixed local polynomial O(β). All fixed-order repeated derivatives of G at one link are O(polyβ); in fact first derivatives and G are O(β).

Here are uniform quantitative locality details for the relative *fermion* terms, not an assertion that J itself is local or uniformly bounded. On the one-particle space write B=I-S with S=κΣ(T_i+T_i*) and ||S||≤ρ*<1. Every S^n has spatial range ≤n. The absolutely convergent binomial series for B^-1, B^1/2, B^-1/2 have coefficients bounded by a fixed polynomial in n, with geometric multiplier ρ*^n. A nonzero positive-order derivative of S is a bounded finite-rank matrix supported at the endpoints of the differentiated link; mixed derivatives of S at distinct links vanish. Differentiate a fixed number of times through a series: the terms have at most a polynomial-in-n number of choices of insertions of these local matrices, undifferentiated stretches bounded by ρ* to their length. Bound trace norm using the rank of one differentiated matrix, the rest by operator norms. If a term contains designated derivatives at e and f with distant supports, it must have a spatial stretch of length ≥d(e,f)−O(1) joining those supports, otherwise the product vanishes. Hence the nuclear-norm sum over such terms is bounded by C_s exp(−c_s d(e,f)) (sum n^k ρ*^(n-O(s)) over n≥distance). Similarly a term with one designated derivative at e and an external row or column outside the radius R ball about e needs a stretch of length ≥R−O(1), giving nuclear tails ≤C_s exp(−c_s R). These assertions also hold for the products Q^-1 D_e Q and Q^T D_e A Q: expand Q,Q^-1 by the same convergent series, with each derivative of A finite rank supported at e, and sum over total lengths; finitely many factors contribute only another fixed polynomial in total length. A mixed derivative at e,f in these products still has the designated local insertions, so its path length must connect them. The scalar Tr(B^-1 D_e B) and its derivatives obey the same distant derivative estimates by the fixed-rank trace argument. The gauge scalar part D_e log v has support in a fixed link neighborhood, so distant derivatives vanish exactly.

Consequently, for each e,a write G_e scalar local (O(β), plus exponentially derivative-local determinant scalar O(1)) plus Fock even quadratic with norm O(1), with the latter approximable in operator norm by even quadratic supported on spatial Fock modes in any ball R around e, error C exp(−cR). The same applies to adjoints and finitely many fixed repeated derivatives at e; any fixed derivative word of such coefficients containing a distant link f is O(exp(−c d(e,f))) in operator norm (allow polyβ harmlessly). Commutators across e,f of the Fock multipliers (and fixed derivatives at their respective links) are bounded by C exp(−c d(e,f)): choose disjoint balls of radius floor(d/3) and use exact CAR commutation of even operators in disjoint mode supports, plus nuclear tail estimates. Mixed derivatives of those commutators obey the corresponding distant bound by product rule. Scalars commute. Constants uniform finite torus volume, compatible all-AP axes, fixed derivative count and the above κ window; no pointwise gauge positivity beyond the actual positive site factor, no overlap operator.

## 3. Actual Cholesky-site derivative moment bound: use gauge-invariant Casimir, NOT individual D trace AM–GM

The original midpoint thermal moment bound, used in the frozen R113 magnetic audit, is `ν_X((1+j_e)^m)≤C_m β^(m/2)` for every fixed m. It uses the exact local electric multiplier kernel from `original_electric_spin_exponential_moments.md` e51c0833e60f793290b59e3047ee3a8de7168916, based on signed TV≤1+sp in R78 (compact Wilson class averaging with s=β^-1/2); no site law assumption. We derive a site moment under T from this. A direct trace AM–GM applied to D_(e,a) would be wrong: the derivative can leave the Gauss-invariant Hilbert sector, so its swapped spectral index could be unphysical. We instead use invariant R_e.

For X eigenvector ψ_i with λ_i>0 put η_i=Yψ_i/sqrtλ_i, the corresponding normalized T eigenvector. Since D commutes K^(1/2), and (DJ*)=G* J*, the exact differential identity on smooth vectors is

    D(Yψ) = Y(Dψ) + G* Yψ.
    Y R_e ψ = [−Σ_a(D_(e,a)−G_(e,a)*)²] Yψ.

The relative on-site lower-order terms obey (using ||G||,||DG||≤Cβ)

    ||R_e η_i||
       ≤ ||Y R_e ψ_i||/sqrtλ_i + Cβ ||R_e^(1/2) η_i|| + Cβ²
       ≤ 2||Y R_e ψ_i||/sqrtλ_i + C'β².

The first inequality expands the square; ||D_a η||≤||R_e^(1/2)η|| and fixed number of generators. For the second, normalized ||η||=1 and spectral Cauchy–Schwarz give ||R_e^(1/2)η||≤sqrt(||R_eη||), then Young absorbs half ||R_eη||. Square, sum with actual weight p_i=λ_i^N/Z, use physical spectral decomposition of Y*Y=X and **selfadjoint gauge-invariant R_e**:

    Z^-1 Σ_i λ_i^(N−1)||Y R_e ψ_i||²
      = Z^-1 Σ_ij λ_i^(N−1) λ_j |(R_e)_(ji)|²
      ≤ Z^-1 Σ_ij [(N−1)/N λ_i^N + (1/N) λ_j^N] |(R_e)_(ji)|²
      = ν_X(R_e²).

Only invariant physical intermediate states occur; last equality uses the symmetry of matrix-element moduli (both sums are finite by midpoint moments, or use nonnegative trace monotone convergence). Thus `ν_T(R_e²)≤C(ν_X(R_e²)+β⁴)≤Cβ⁴` and ν_T(R_e)≤Cβ². More generally `Y R_e^k ψ=widetilde R_e^k Yψ` by the exact differential identity, with `widetilde R_e=−Σ(D−G*)²`. Difference R_e^k−widetilde R_e^k has order at most 2k−1 with lower coefficients bounded polyβ by §2. Every derivative word in this one link of length j≤2k−1 has norm ≤C_k||(1+R_e)^(k−1/2)η|| by decomposition into one-link spin irreps, since ||D_a|| in spin j_e≤C j_e and R_e is central. Interpolation/Young with ε chosen inverse-polyβ absorbs this lower order against ||R_e^kη|| at polyβ cost. The same gauge-invariant selfadjoint R_e^k AM–GM yields ν_T(R_e^(2k))≤polyβ for fixed k.

For commutator estimates below only k=1 is necessary. Individual derivative norms on physical T vectors cost at most these Casimir moments with **no trace swap on individual derivatives**. Two derivatives on one link are bounded in norm by C||R_eη||. On two distinct links, D_e and D_f commute with each other and with both central Casimirs; ||D_e D_f η||²≤C<η,R_e R_f η>≤(C/2)(||R_eη||²+||R_fη||²). Thus thermal averaged norms of such words of order≤2 are O(polyβ), including acting outside the physical subspace before taking the norm. This is an actual site-moment comparison, not a conjectured uniform equivalence of X and T electric distributions.

## 4. Relative site f-sum: quasi-local rather than exactly disjoint commutator cost

For a single link e set A_e=J^-1 (R_e/β) J, with its formal adjoint A_e*=J* (R_e/β) J^{-*}; both on the same smooth core. For each generator a put K_e=(G_e−G_e*)/2 skew, H_e=(G_e+G_e*)/2 Hermitian, L_e=D_e+K_e skew (suppress a only in the next formulas). Then

    A_e=−β^-1 Σ_a (L_e+H_e)²,     A_e*=−β^-1 Σ_a (L_e−H_e)²,
    B_e=(A_e+A_e*)/2=−β^-1 Σ_a (L_e²+H_e²),
    C_e^anti=(A_e−A_e*)/2=−β^-1 Σ_a (L_e H_e+H_e L_e).

All A_e and adjoints preserve the physical smooth space because f_e and J do; the individual L,H need not. For f=Σ_e φ_e f_e define A,B,C^anti by corresponding linear combinations. The centered constant shifts only B and drops commutators. Exact relative site double commutator is

    R_f=J^-1[f,[f,Csite]]J^{-*}
       = A²+(A*)²−2AA*=4(C^anti)²+2[B,C^anti].

First term is nonpositive form by formal skew adjointness and smooth compact Haar integration by parts. Thus the positive upper cost consists of [B_e,C_f^anti]. For nearby links (including e=f) norm form Cauchy–Schwarz gives
    |ν_T([B_e,C_f^anti])|≤2 sqrt(ν_T(||B_e·||²) ν_T(||C_f^anti·||²))≤polyβ
by §2 and §3 (operators order 2 and 1 respectively with uniformly polyβ coefficients).

For distinct distant links write the brackets, with individual fixed generator indices at e,f, as
    U=[L_e,L_f]=D_e K_f−D_f K_e+[K_e,K_f],
    V=[L_e,H_f]=D_e H_f+[K_e,H_f],
    W=[H_e,L_f]=−D_f H_e+[H_e,K_f],
    Z0=[H_e,H_f].
The first formula uses commutation of left derivatives on two distinct link factors, not Lie generators on the same link. All four are multipliers with norms ≤polyβ exp(−c d(e,f)) by §2, as are their first derivatives at e or f (each differentiated far bracket still contains a cross derivative or an even-operator commutator; fixed repeated derivatives at e/f were justified there). Expand

    [L_e²+H_e²,L_f] = L_e U+U L_e+H_e W+W H_e,
    [L_e²+H_e²,H_f] = L_e V+V L_e+H_e Z0+Z0 H_e.

Then the summand of β²[B_e,C_f^anti] is the first displayed expression times H_f on both sides plus the second expression times L_f on both sides. Normal order (move D past multiplier using derivative product rule); resulting operator has order ≤2, derivatives only in e,f, with all coefficients bounded polyβ exp(−c d(e,f)). In this normal ordering a D_e from first expression can differentiate U, and a D_f in L_f terms may differentiate a D_e V coefficient; if necessary use the same bounds in §2 for up to two additional derivatives at e,f. No large-order derivative or quasi-local differential principal part is needed. Hence by §3 and pointwise coefficient sup bound,
    |ν_T([B_e,C_f^anti])|≤C polyβ exp(−c d(e,f)).
This includes near pairs after increasing constant (use previous estimate there). Since the link torus is three-dimensional and roster finite, row sums of exp(−c d) are uniformly bounded, so
    ν_T(R_f) ≤2 Σ_ef |φ_e φ_f| |ν_T([B_e,C_f^anti])|
             ≤ C polyβ Σ_e |φ_e|²,
using symmetry of the distance and the elementary 2|φ_e φ_f|≤φ_e²+φ_f². All summands of the relative form are absolutely integrable in actual ν_T at fixed finite volume and profile by the site Casimir norm estimates. We did not assert that J factorizes across gauge links; only its local *relative* derivative coefficients have the above summable commutators, whereas the original Fock Cholesky factor is retained.

## 5. Exact midpoint trace bridge, including unbounded Casimir domains

f commutes K, so on smooth core
    [f,[f,X]]=K^(1/2)[f,[f,Csite]]K^(1/2).
All terms f²X, Xf², fXf extend bounded at fixed finite volume, since f commutes K^(1/2) and the latter is smoothing; thus the left side is a bounded extension with unambiguous trace against X^(N−1). For each ψ_i, v=K^(1/2)ψ_i is smooth, Yψ_i=J*v=sqrtλ_i η_i. Pointwise operator congruence on the smooth core gives
    <ψ_i,[f,[f,X]]ψ_i>=λ_i<η_i,R_f η_i>.
Pass to the weighted spectral sum (site norm estimates give absolute convergence, left bounded operator trace), obtaining the **exact** identity
    Z^-1 Tr(X^(N−1)[f,[f,X]])=ν_T(R_f).
This avoids cycling an unbounded Casimir or inverse through a trace.

The true midpoint centered electric covariance (c(t)=Z^{-1}operatorname{Tr}(f X^t f X^{N-t})) uses spectral form limits. For endpoints it is the actual thermal second moment ν_X(f²), finite by the true midpoint moments and the finite number of profile terms at each cutoff. For t between cuts, bounded spin truncation gives the stated original one-cut modified-kernel reading; positive spectral sum convergence follows by domination with (lambda_i^{N-t}lambda_j^t≤(1-t/N)lambda_i^N+(t/N)lambda_j^N), symmetry of f and ν_X(f²)<∞. This is precisely the unbounded electric-domain argument of `electric_physical_window_candidate.md` §1. Thus (c(t)=sum_{ij} lambda_i^{N-t}lambda_j^t |f_{ji}|²/Z), and directly by the same spectral expansion and bounded double commutator,
    2[c(0)-c(1)] = Z^-1 Tr(X^(N−1)[f,[f,X]]).
No formal unbounded trace cyclicity needed. Nonzero hard clock u uses the original paired-arc f-sum already proved in frozen `magnetic_hard_fsum_candidate113.md`: unequal eigenratio q∈[0,1) contributes weight
    (1−q^N)(1−q²)/(1−2q cos u+q²) ≤ C_c (1−q)(1−q^(N−1))
on z(u)≥c*>0, static equal pair killed exactly. Hence

    0≤c_hat(u)≤C_c polyβ Σ_e |φ_e|²            (hard nonzero u, original f=R_e/β).

This is an actual uniform hard-plane spectral bound for one-cut electric Casimir spatial profile. It has no assumption of RP for the compressed law, no pointwise Pfaffian positivity, no replacing all local thermal j labels by their mean. Fixed spatial profile Fourier normalization ||φ||²=O(1) gives uniform-in-transverse-p hard symbol ≤polyβ. Over soft transverse |p|≤CW, W≥c/N, hard lattice-coefficient contribution O(W³ polyβ) and O(W⁵ polyβ) after the R111 fixed hard interpolation weights O(W²), if applied to this component's own transfer covariance. A mixed component estimate could use Cauchy–Schwarz **only after** identifying actual common source/cut normalization and any same-cut contact errors; this candidate does not do that. R98's one-cut T1 ratio is a specific electric plaquette reading at separated cuts, not the whole temporal clover products of E14; the full original electric/fermionic stress and its nonlocal Ward still require additional supplier. No D06/H3 claim, no score/G changes.

**Unreviewed next step:** independently audit placement orientation, relative-derivative series locality, exact gauge-equivariant site Casimir moment argument, and fixed-volume spectral/domain bridge. Write strict finite algebra Lean plus exact noncommuting finite regression if this candidate is to be published. Do not take an unreviewed proof of the electric extension as part of the already independently frozen magnetic R113 entry.
