# Gaugino bilinears: one survives for each exponent of the affine algebra

Status: formal theory only. Theorem I (a), (c) are written proofs for every simple gauge algebra. Part (b) is proved here for the classical types, is known in mathematics for all types with roots of one length, and is checked by [check_exponents.py](check_exponents.py) for `G_2` and `F_4`. Theorem J in §4, the count for more ghosts, is a written proof for SU(N). Other instances of the same model rederived the proofs and found no error in them. Their additions to the arguments and corrections to other statements are included. A reading by a different model family is pending.

The table in [su3.md](su3.md) contains the classes `(2,b)` with two ghosts and `b = 0, 1, 3, 4, 6, 7`. For SU(2) `b` is even. In the planar limit every `b` occurs ([operators.md](operators.md)). The rule behind this is `b+1 ≢ 0 mod N`, and it has a form for every simple gauge algebra.

## 1. Statement

Let `F` be a homogeneous invariant polynomial of degree `d` on the simple algebra `g`. It defines a class of the tree-level charge with two ghosts and `b = d-2` letters `b`,

    O_F = F_{AB}(b) ∂_1c^A ∂_2c^B,        F_{AB} the second derivatives of F.                                  (0)

In gauge theory this is a gaugino bilinear with `d-2` field strengths. `F = tr b²` gives the gaugino condensate `S`, up to a factor. On the Cartan subalgebra `h` let `α` run through the positive roots, and let `h_0` be the number with `Σ_{α>0} α_aα_b = h_0δ_{ab}`.

Let `ρ` be the restriction of classes to `h`, and `D` the one-loop charge on the tree cohomology.

**Theorem I.** *(a) `ρ(D O_F) = 0` if and only if on `h`*

    ∂_a∂_bF = ν Σ_{α>0} α_aα_b (α·∂F)/(α·β),        ν = (d-1)/h_0.                                               (1)

*Every scalar class with two ghosts, one derivative on each, whose variation vanishes on `h`, is on `h` such an `O_F`.*

*(b) Let `g` be classical or simply laced. The solutions of (1) of degree `d` are counted by the exponents of the untwisted affine algebra of `g`: their number is the number of exponents `e` of `g` with `d-1 ≡ e` modulo the Coxeter number. For SU(N) there is one solution for each `d ≥ 2` with `d ≢ 1 mod N`, and none for the other `d`:*

    F_d(b) = Res_{x=∞} det(x-b)^{(d-1)/N} dx.                                                                   (2)

*(c) No nonzero combination of the `O_F` is exact, in any order of the loop expansion.*

For `G_2` and `F_4` the statement (b) is checked for `d ≤ 40` and `d ≤ 32`.

So (1) is necessary for `O_F` to survive. For SU(N) it is also sufficient, by Proposition K in §4. For the other groups it is sufficient where `ρ` is injective on the tree classes with three ghosts and four derivatives. So the one-loop page of SU(N) has one class of this type for each `b` with `b+1 ≢ 0 mod N`. The first degree in which nothing survives is `d = N+1`, at `p^Nq^N`. In the other degrees one combination of the invariants of degree `d` survives, and the others are lifted, from `d = 4` on. For `N → ∞` one combination survives in every degree, in agreement with the planar rule.

**Examples for SU(3).** `F_2 = tr b²`, `F_3 = tr b³`, `F_5 = tr b² tr b³`, `F_6 = 8(tr b³)² + (tr b²)³`, up to factors. In degree four `(tr b²)²` fails. In degree six there are two invariants, and only this combination survives. For `d = 6` (2) gives `q²-p³/9` with `det(x-b) = x³+px+q`.

**Where (1) comes from in mathematics.** For roots of one length (1) says that `F` is a twisted period of the Frobenius manifold `h/𝒲`, or that the functions `∂_aF` are annihilated by the Dunkl operators with parameter `(d-1)/h_0`. All polynomial solutions are then known: M. Feigin and A. Silantyev, [arXiv:1110.1946](https://arxiv.org/abs/1110.1946), Corollary 4.9 and §5, following Dunkl for type A. This gives (b) for the types A, D and E, including (2). What this note adds is the relation to the supercharge, and the types B, C, F, G, where the roots in (1) keep their two lengths and the parameter is not constant.

## 2. Proof of (a) and (c)

By localization.md (3), with `γ_i = ∂_iγ`,

    Dγ_e = Σ_α α_e (α·γ_1)(α·γ_2)/β_α,        Dβ_a = -Σ_α α_a {β_α,γ_α}/β_α.

Put `c_g = Σ_α α_g αα^T/β_α`, symmetric matrices with symmetric entries `c_{gab}`. Let `X = P_{ab}(β)γ_1^aγ_2^b`. Only the part with symmetric `P` is a scalar of the rotations, and by localization.md, Corollary F, the other part does not matter for classes.

*Terms with a second derivative of a ghost.* The coefficient of `γ_{11}^g` in `DX` is `Σ_α (α_g/β_α)(α·γ_2)(Pα·γ_2)`, and `γ_{12}^g`, `γ_{22}^g` have the same coefficient matrix. It vanishes if and only if

    [c_g, P] = 0        for all g.                                                                               (C1)

*Terms with a derivative of `β`.* The terms with `β_2` follow from those with `β_1` by symmetry. The coefficient of `β_1^gγ_1^a` in `DX` is a two-form in `γ_2`. With `∂_dc_{gae} = -Σ_α α_gα_aα_eα_d/β_α²` it vanishes if and only if

    Σ_c ( c_{gec} ∂_cP_{ab} + ∂_cc_{gae} P_{cb} ) - (e ↔ b) = 0.

`∂_cc_{gae} = ∂_ac_{gce}`, and the derivative of (C1) with respect to `β_a` gives `Σ_c (∂_ac_{gec}P_{cb} + c_{gec}∂_aP_{cb}) - (e ↔ b) = 0`. So the condition becomes `Σ_c c_{gec}T_{c,ab} - (e ↔ b) = 0` with `T_{c,ab} = ∂_cP_{ab} - ∂_aP_{cb}`. Contract with `β_g`. Since `Σ_gβ_gc_g = h_0·1`, this gives `T_{e,ab} = T_{b,ae}`. A tensor that is antisymmetric in the first two places and symmetric in the first and third is zero. So `T = 0`, that is

    P_{ab} = ∂_a∂_bF .                                                                                          (C2)

`F = β_aβ_bP_{ab}/d(d-1)` is again a polynomial, and it is invariant under the Weyl group. By Chevalley it is the restriction of an invariant polynomial on `g`. Conversely (C1) and (C2) give `DX = 0`.

*The commutant.* `Dγ_e` is `X` with `P = c_e`. So `D² = 0` and (C1) give `[c_g,c_e] = 0`. (These are the WDVV equations of the prepotential `½Σ β_α² log β_α`.) Hence `u∘v = Σ_g u_gc_gv` is a commutative and associative product on `h`, with unit `β/h_0`. If `P` commutes with all `c_g`, then `P(u∘v) = u∘Pv`, so `Pu = u∘P(β/h_0)`. By Euler `∂_a∂_bF β_b = (d-1)∂_aF`. So `P = ((d-1)/h_0) Σ_g ∂_gF c_g`, which is (1). Conversely (1) implies (C1), and `P` is a matrix of second derivatives by its form. Since `ρ(O_F)` is `X` with (C2), this proves (a). ∎

*(c).* An `m`-loop term maps `(r,j,b)` to `(r+1,j+2m,b-m)`. A source of a class with `(r,j) = (2,2)` has one ghost and `2-2m` derivatives. The ghost carries at least one derivative, so `m = 0`. And `O_F` is not exact at tree level, because `ρ(O_F) ≠ 0`. ∎

That `O_F` is closed beyond one loop is not claimed. For SU(3) it holds through `b = 4` by the table of su3.md, and for `b = 6` under the assumption made there for `w = 7`.

## 3. Proof of (b) for the classical types

**A recursion.** Let `F = Σ a(m) x^m` be homogeneous in `N` variables with

    (x_i-x_j) ∂_i∂_jF + ν(∂_iF - ∂_jF) = 0        for all i ≠ j.                                                (3)

This holds if and only if for any two places, the other exponents being fixed,

    (q+1)(p-ν) a(p,q+1) = (p+1)(q-ν) a(p+1,q).                                                                  (4)

One solution is the coefficient of `t^d` in `Π_i (1-tx_i)^ν`, where `a(m)` is the product of the numbers `(-ν)(1-ν)…(m_i-1-ν)/m_i!`. If `ν` is not a non-negative integer, no factor in (4) vanishes, and it is the only one.

If `ν` is a non-negative integer, (4) with `q = ν` gives `a(p,ν+1) = 0` for `p ≠ ν`. Let the sum of the exponents be at most `Nν+1`, and take a vector with an entry `s > ν`. Unless it is a permutation of `(ν+1,ν,…,ν)`, it also has an entry `t < ν`. If `s = ν+1`, the coefficient is zero. Otherwise (4) expresses it by the vector with `s-1` and `t+1` in these places. So in the end each such coefficient is zero or a multiple of the one at a permutation of `(ν+1,ν,…,ν)`.

*SU(N).* Extend `F` to `C^N` by translation invariance, with roots `e_i-e_j` and `h_0 = N`. For `i ≠ j` (1) is (3), and the diagonal follows since both sides have zero row sums. If `ν = (d-1)/N` is not an integer, the solution above is the only candidate, and it is translation invariant:
`Σ_i∂_i Π(1-tx_i)^ν = t(t∂_t-νN)Π(1-tx_i)^ν`, and the coefficient of `t^d` on the right contains `d-1-νN = 0`. This is (2). If `d-1 = Nν`, the sum of the exponents is `Nν+1`. So each vector has an entry above `ν`, and all coefficients are multiples of the value `a_*` at the permutations of `(ν+1,ν,…,ν)`, one number because `F` is symmetric. The coefficient of `Πx_i^ν` in `Σ_i∂_iF` is `N(ν+1)a_*`. So `F = 0`.

*B_n, C_n, D_n.* The roots `e_i±e_j` give for `i ≠ j` `∂_i∂_jF = 2ν(x_i∂_jF - x_j∂_iF)/(x_i²-x_j²)`. In the variables `y_i = x_i²` this is (3) with the same `ν`. The roots `e_i` or `2e_i` only enter the diagonal, and this follows from homogeneity, because both sides of (1) give `(d-1)∂_aF` when contracted with `β`. The numbers `h_0` are `2n-1`, `2n+2`, `2n-2`.
For `F` symmetric in the `y_i`, `d` is even and the exponents in `y` have the sum `d/2`. For `C_n` and `D_n` `ν` is not an integer, because `d-1` is odd and `h_0` even. So there is one solution for each even `d`. For `B_n` `ν` can be an odd integer. Then `d/2 = nν-(ν-1)/2 ≤ nν`. A vector with an entry above `ν` has one below `ν`, and the end point `(ν+1,ν,…,ν)` is excluded by the sum. So these coefficients vanish, and the others are connected by (4) without a zero. So there is at most one solution. It exists: the polynomial `Π(1-ty_i)^ν` has a nonzero coefficient at `t^{d/2}`, because `d/2 ≤ nν`. These are the exponents `1, 3, 5, …`, all odd numbers for `B_n` and `C_n`.
For `D_n` there are also the `F = x_1⋯x_n·G(y)`, with half-integer exponents in `y`. (4) with `p = -½` says that an entry `½` forces all others to be `ν`. If `ν` is not in `½+Z`, every coefficient is a multiple of one with an entry `½` and another entry different from `ν`, so `F = 0`. If it is, `d/2 = (n-1)ν+½`. As before all entries are at most `ν`, so an entry `½` leaves only `ν` for the others, and there is at most one solution. It exists: take `a(m) = Πf(m_i)` with `f(½) = 1` and `f(s+1) = f(s)(s-ν)/(s+1)`, which vanishes for entries above `ν`. So `d-1 = (n-1)·(odd number)`, which is the additional exponent `n-1` modulo `2n-2`. ∎

**The other types.** For `E_6, E_7, E_8` see the reference in §1. The check confirms them, and `G_2` and `F_4` with their two lengths, by the ranks of (C1) on all invariant polynomials: `d ≤ 40` for `G_2`, `32` for `F_4`, `30`, `38` and `62` for `E_6, E_7, E_8`.

## 4. More ghosts

Products of the bilinears `O_F` are closed. Consider all words on the Cartan subalgebra of SU(N) with `2k` ghosts, one derivative on each ghost and none on `b`, that are invariant under the Weyl group. Call such a word closed if `D` annihilates it.

**Theorem J.** *Let `1 ≤ k ≤ N-1`. The number of independent closed words with `2k` ghosts and `b` letters `b` is the coefficient of `t^b` in*

    G_{N,k}(t) = (1-t^{N-k}) / ( (1-t^N) (1-t)(1-t²)⋯(1-t^k) ).                                             (5)

The proof is written for the restriction to the Cartan subalgebra. A closed word there is a class of the one-loop page if it comes from a tree class whose variation is zero, for which see Proposition K below.

*Notation.* `l = N-1`, `λ(x) = Π_a(x-β_a)` with `Σβ_a = 0`, `q_1, …, q_l` the zeros of `λ'`, so `Σq_i = 0`, `c = λ(0)` and `w_i = λ(q_i)`. The invariant polynomials of `β` are the symmetric polynomials of the `q_i` with coefficients in `C[c]`. The degrees are 1 for `q_i` and `N` for `c`. Where the `q_i` are distinct and the `w_i` not zero, the `w_i` are local coordinates on `h`. Polynomials in the `q_i` are always taken modulo `Σq_i = 0`. For a set `I` of `k` indices let `J` be its complement, with `m = l-k` elements.

**Step 1: coordinates.** From `λ(β_a) = 0` and the Lagrange formula

    ∂λ(x)/∂w_i = λ'(x)/((x-q_i)λ''(q_i)),     ∂β_a/∂w_i = -1/((β_a-q_i)λ''(q_i)),     ∂q_i/∂w_j = -1/((q_i-q_j)λ''(q_j))   (i ≠ j).

Since `Σ_a 1/(q_i-β_a) = 0`, the vectors `∂/∂w_i` are orthogonal, and `h_i² := |∂/∂w_i|² = -1/(w_iλ''(q_i))`. They are eigenvectors of all matrices `c_g` of §2, because with `ψ_a = 1/(q_i-β_a)` one finds `c_gψ = -ψ/(q_i-β_g)`. With `Σ_aψ_a² = -λ''(q_i)/w_i` it follows that `w_i∂/∂w_i` are the idempotents of the product `u∘v`. For `i ≠ j` put

    A_ij = ∂ log h_i/∂w_j = 1/((q_i-q_j)²λ''(q_j)).                                                          (6)

The second equality follows from the formulas above. The Lamé equations of the flat metric `Σh_i²dw_i²` give `∂_kA_ij = A_ikA_kj + A_ijA_jk - A_ijA_ik` for distinct `i, j, k`.

**Step 2: form of the closed words.** In terms of the product `Dγ = γ_1∘γ_2` and `Dβ = -(β_1∘γ_2 - β_2∘γ_1)`. Let `f_i` be the unit vectors along `∂/∂w_i`, `ξ_i = f_i·γ_1`, `ζ_i = f_i·γ_2` and `θ_i = ξ_iζ_i`. The second derivative `∂_1γ_1` occurs in `DX` only through `Dγ_1 ∋ ∂_1γ_1∘γ_2`. Its coefficient vanishes if and only if `ζ_i ∂X/∂ξ_i = 0` for every `i`. In the same way `∂_2γ_2` gives `ξ_i ∂X/∂ζ_i = 0`. For each `i` these two equations leave only `1` and `ξ_iζ_i`. The derivative `∂_1γ_2` gives nothing new, because its two contributions cancel on each `ξ_iζ_i`. So

    X = Σ_{|I|=k} X_I(β) θ_I,        θ_I = Π_{i∈I} θ_i.

**Step 3: the differential equations.** Let `τ_j = Dw_j`, a combination of `ζ_j` and `ξ_j`. So `τ_jθ_j = 0`. For `X` of this form

    DX = Σ_I Σ_{j∉I} (𝔇_jX)_I τ_jθ_I,        (𝔇_jX)_I = ∂X_I/∂w_j - Σ_{i∈I} A_ij (X_{I-i+j} - X_I).               (7)

*Proof for `k = 1`.* By §2 the matrices of the form `P = Σ_iX_if_if_i^T` satisfy (C1) for arbitrary functions `X_i`, and `DX` is then a linear function of `T`, the exterior derivative of the vector-valued form `P dβ = Σ_i X_ih_idw_i f_i`. For all `X_i = 1` this is `dβ`, which is closed. With `df_i = Σ_j(…)f_j` and `∂h_i/∂w_j = A_ijh_i` one gets `T = Σ_{i≠j} h_i(𝔇_jX)_i dw_j∧dw_i f_i`. So `DX = Σ_{i≠j}(𝔇_jX)_iΩ_ij` with elements `Ω_ij` that do not depend on `X`. The derivatives `∂X_i/∂w_j` enter only through `(DX_i)θ_i`, so `Ω_ij = τ_jθ_i`.
*General `k`.* Comparing the coefficients of `X_i` for `k = 1` gives `Dθ_i = Σ_{j≠i}(A_ijτ_jθ_i - A_jiτ_iθ_j)`, and by step 2 there are no terms with second derivatives of the ghosts. Now (7) is the Leibniz rule. ∎

The elements `τ_jθ_I` with `j ∉ I` are linearly independent. So `X` is closed if and only if `(𝔇_jX)_I = 0` for all `I` and `j ∉ I`. The operators `𝔇_j`, `𝔇_{j'}` commute on the components with `j, j' ∉ I`. Here `(𝔇_jX)_{I-i+j'}` is defined, since `j ∉ I-i+j'`. The terms with a single `i ∈ I` reduce to `k = 1`, where this is the identity below (6). For different `i, i' ∈ I` there are the terms `A_{ij'}A_{i'j}X_{I-i-i'+j+j'}`, symmetric under the exchange of the pairs `(i,j')` and `(i',j)`, and the terms `-A_{ij'}A_{i'j}X_{I-i+j'}`, which occur in both orders.

**Step 4: polynomials.** Invariance under the Weyl group means that `X` is given by one function `g = X_I(q_I; q_J; c)`, symmetric in the `q_i` with `i ∈ I` and in those with `j ∈ J`. The words with polynomial coefficients correspond to the polynomials `g`. For `X` acts on `Λ^kh` as a matrix with polynomial entries, and the `X_I` are its eigenvalues, up to a common sign. So they are integral over `C[q,c]`. They are also rational functions of `(q,c)`: `X_I` is the matrix element of `X` between the vectors `f_I`, which are proportional to products of the `(1/(q_i-β_a))_a`, and their signs drop out. So it is rational in `β` and `q`, and by the invariance of `X` symmetric in the `β_a` for fixed `q`. Since `C[q,c]` is a polynomial ring, it is integrally closed, and the `X_I` are polynomials. A relabelling of the `q_i` relabels `I`, so one function `g` is enough. Conversely the `q_i` are the eigenvalues of the matrix `Q`, the compression of `diag(β_a)` to `h`, with the eigenvectors `f_i`. A polynomial `g` can be written as a symmetric polynomial in the `q_i`, `i ∈ I`, with coefficients in the invariants. So `X` acts on `Λ^kh` as a polynomial in the commuting matrices `Q` on the `k` factors. The degree of `g` is `b`.

Let `M` be the space of these polynomials `g`. Its generating function is

    M(t) = (1-t) / ( (1-t^N) Π_{i=1}^k(1-t^i) Π_{i=1}^m(1-t^i) ).

**Step 5: counting.** For `j ∈ J` put `𝔅_j = λ''(q_j)𝔇_j`. By (6) and step 1, with `s_ij` the exchange of `q_i` and `q_j`,

    𝔅_jg = ∇_jg - Σ_{i∈I} (s_ijg - g)/(q_i-q_j)²,        ∇_j = Σ_{i≠j} (∂_i-∂_j)/(q_j-q_i) + (λ'(0)/(-q_j)) ∂_c.

`𝔅_jg` is a polynomial: at `q_i = q_j` with `i ∈ I` the poles of the two terms cancel, and for `i ∈ J` `g` is symmetric. Let `p_r = Σ_{i=1}^l q_i^r` for `r = 2, …, m+1`. Multiplication by `p_r` commutes with `s_ij`, so `[𝔅_j, p_r] = ∇_jp_r`, and

    ∇_jp_r = -r Σ_{i≠j} (q_i^{r-1}-q_j^{r-1})/(q_i-q_j) = -r ( (l-r+1) q_j^{r-2} + Σ_{s=1}^{r-2} p_s q_j^{r-2-s} ).

Here `l-r+1 ≥ l-m = k ≥ 1`. So the `m×m` matrix `Z = (∇_jp_r)` is the Vandermonde matrix of the `q_j`, `j ∈ J`, times a triangular matrix with entries in `C[p]` and constant nonzero diagonal. Put

    E_r = Σ_{j∈J} (Z^{-1})_{rj} 𝔅_j,        r = 2, …, m+1.

* *`E_r` maps `M` to `M` and lowers the degree by `r`.* For a permutation `σ` of `J` one has `σ(𝔅_jg) = 𝔅_{σj}g`, and `𝔅_jg` is symmetric in the `q_i` with `i ∈ I`. By Cramer's rule the product with the inverse Vandermonde matrix is an antisymmetric polynomial in the `q_j`, `j ∈ J`, divided by the Vandermonde determinant. So it is a symmetric polynomial. The inverse of the triangular matrix is polynomial in the `p_s`.
* *`[E_r,p_s] = δ_rs`,* by definition.
* *`[E_r,E_s] = 0`.* From `𝔇_j = Σ_r(∂p_r/∂w_j)E_r` and `[𝔇_j,𝔇_{j'}] = 0`. The functions `∂p_r/∂w_{j'}` are invariant under `s_ij` for `j ≠ j'`, so `𝔇_j` acts on them as the derivative. These terms are symmetric in `j, j'` and cancel. What remains is `Σ_{r,s}(∂p_r/∂w_j)(∂p_s/∂w_{j'})[E_r,E_s] = 0`, first for `j ≠ j'` and trivially for `j = j'`, and the matrix is invertible.

So `M` is a module over the Weyl algebra of the `p_r` and `E_r = ∂/∂p_r`, and the `E_r` are locally nilpotent because the degrees are bounded below. Therefore `M = W ⊗ C[p_2, …, p_{m+1}]`, where `W` is the common kernel of the `E_r`, which is that of the `𝔇_j`. This is the space of closed words, and

    W(t) = M(t) Π_{r=2}^{m+1}(1-t^r) = (1-t^{m+1}) / ( (1-t^N) Π_{i=1}^k(1-t^i) ),        m+1 = N-k.   ∎

**Corollary.** *The space of closed words is isomorphic to* `C[c] ⊗ C[q_1,…,q_k]^{S_k}/(h_{N-k})`, *with the complete symmetric polynomial `h_{N-k}`.* For `W ≅ M/(p_2,…,p_{m+1})M`. On the locus `p_1 = ⋯ = p_{m+1} = 0` the symmetric functions of the `q_j`, `j ∈ J`, are determined by the `q_i`, `i ∈ I`, and what remains is the relation `h_{m+1}(q_I) = 0`. There `λ(x) = x^N +` a polynomial of degree at most `k-1`. So a closed word is determined by its values for such `λ`, and these are arbitrary.

**The bilinears in closed form.** Let `ζ = λ(x)^{1/N} = x + O(1/x)` be the coordinate at `x = ∞` and `x(ζ)` its inverse. *For the invariant polynomial (2) of degree `d = b+2` the component `X_i` of `O_F` is, up to a nonzero constant that depends only on `b` and `N`,*

    X̃_b(q_i) = coefficient of ζ^{-b-1} in 1/(x(ζ)-q_i) = q_i^b + ⋯ .                                         (8)

*The constant is `-(b+1)²/N`. Where `b+1 ≡ 0 mod N` the coefficient is zero.*

*Proof.* Let `[ ]` be the coefficient of `x^{-1}`, `s = (b+1)/N`, `F = [λ^s]`. Then `∂_aF = -s[λ^s/(x-β_a)]`. Differentiate with respect to `w_i` by step 1, use `sλ^{s-1}λ' = (λ^s)'` and integrate by parts. The result is `∂²F/∂w_i∂β_a = -s[λ^s/(x-q_i)²] ∂β_a/∂w_i`, so `X_i = -s[λ^s/(x-q_i)²]`. Since `λ^s = ζ^{b+1}`, a second integration by parts gives `[ζ^{b+1}/(x-q_i)²] = (b+1)[ζ^bζ'/(x-q_i)]`, which is `b+1` times (8). For the last statement let `x_1, …, x_N` be the zeros of `λ(x) - ζ^N`, that is `x(ωζ)` for the `N`-th roots of unity `ω`. Then `Σ_r 1/(x_r-q_i) = -λ'(q_i)/(λ(q_i)-ζ^N) = 0`. ∎

By partial fractions also `Σ_r Π_{i∈I} 1/(x_r-q_i) = 0` for every set `I` of `k ≤ N-1` different critical points. So the products of `k` bilinears satisfy the relations

    Σ_{b_1+⋯+b_k = nN-k} X̃_{b_1}X̃_{b_2}⋯X̃_{b_k} = 0,        n = 1, 2, …,                                      (9)

where `X̃_b` stands for the closed word `Σ_iX̃_b(q_i)θ_i`. For `k = 2` the first one removes one class at `b = N-2`. There are further relations.

**Do the products span the closed words?** In every case computed they do, but I have no proof for all degrees. By the corollary it is enough to look at the locus where `λ = x^N +` a polynomial of degree at most `k-1`, and there (8) is quickly evaluated. [check_span.py](check_span.py) computes the rank of the products at random points of this locus modulo a prime. This rank is a lower bound for the rank over the rational numbers, and Theorem J is an upper bound. So equality proves the statement in that degree. It holds for `3 ≤ N ≤ 8` in all degrees up to

| `k` | 2 | 3 | 4 | 5 | 6 |
|---|---|---|---|---|---|
| `b ≤` | 30 | 24 (`N ≤ 6`), 22 (`N = 7, 8`) | 20 (`N ≤ 6`), 18 (`N = 7, 8`) | 16 | 14 (`N = 7`) |

for all `k ≤ N-1` except `N = 8`, `k = 6, 7`. The operator `∂_c` maps the closed words of degree `b+N` onto those of degree `b`, and products to combinations of products, because `∂_cX̃_b = ((b+1)/N-1)X̃_{b-N}`. So if the products span in one degree, they span in all lower degrees that differ from it by a multiple of `N`. In the cases tried (`--ordered`) even the products without symmetrization, `X̃_{b_1}(q_1)⋯X̃_{b_k}(q_k)`, span `C[c,q_1,…,q_k]/(h_{N-k})`.

**From the Cartan subalgebra to full colour.** For SU(N) the bilinears need no condition beyond (1).

**Proposition K.** *(a) For every `N ≥ 2` and `d ≥ 2` the operator `O_{F_d}` of (2) has `D O_{F_d} = 0` in the tree cohomology of SU(N), in full colour.*
*(b) So every product of these operators is a class with zero variation. If it does not vanish on `h`, it is not exact at any loop order. Every closed word of Theorem J that is a combination of such products is the restriction of such a class. This holds for all closed words with `b ≤ N-k`, and wherever [check_span.py](check_span.py) proves that the products span.*

*Proof of (a).* Work first with trace polynomials in the letters of `gl_∞`, relative to `gl_∞`, so without undifferentiated ghosts, and before any trace relation. For SU(N) the letters `x` are replaced by `x - tr x/N`.
1. *The tree cohomology of the trace polynomials.* By Loday–Quillen and Tsygan it is the free supercommutative algebra on the single-trace classes, and these are dual to the reduced cyclic homology of `A = C[z_1,z_2|ε]`, where `ε` belongs to the letter `b`.
2. *A combination of single-trace classes that vanishes for `1×1` matrices is zero.* The restriction to `1×1` matrices is dual to the map from (super)symmetric words to cyclic words, `a_0a_1⋯a_n → Σ_σ ±(a_{σ0},…,a_{σn})`. `A` is a free supercommutative algebra. So its reduced cyclic homology is `Ω^n/dΩ^{n-1}`, and `Ω^0/C` for `n = 0`, by Hochschild–Kostant–Rosenberg and the Poincaré lemma. There the symmetrized word is a nonzero multiple of `a_0da_1⋯da_n`, because modulo exact forms an exchange of `a_0` with `a_i` gives only a sign. These forms span, so the map is onto and its dual is injective.
3. *A class with at most `N` letters that vanishes on diagonal `N×N` matrices is zero.* On diagonal matrices a single-trace class becomes `Σ_a f(x_a)`, with linearly independent `f` by 2. In a relation between products let `m` be the largest number of traces. A trace has at least one letter, so `m ≤ N`. The part that depends on `m` different eigenvalues comes only from the products with `m` traces. It is the symmetrization of `f_1⊗⋯⊗f_m`, and these are linearly independent.
4. *`d ≤ N`.* `O_{F_d}` is closed as a trace polynomial, because `F_d` is invariant. `D` acts on trace polynomials with `N` as a symbol ([operators.md](operators.md)), and it anticommutes with the tree charge there, since it does so for all large matrices. `D` does not change the number of letters. So `D O_{F_d}` is a class with `d ≤ N` letters. It vanishes on the Cartan subalgebra of SU(N) by Theorem I. It does not see the trace parts, because `F_d` is translation invariant and the letters that `D` contracts or produces are in commutators. By 3 it is exact as a trace polynomial.
5. *All `N`.* Fix `d` and let `N` be a symbol. By (2) `F_d` is the coefficient of `x^{-1}` in `x^{d-1} exp(-((d-1)/N) Σ_k tr b^k/(kx^k))`. So the coefficients of `D O_{F_d}` are Laurent polynomials in `N`, and so are the components of its class in the cohomology of 1, which has finite dimension for `d` letters with given derivatives and does not depend on `N`. By 4 they vanish for all integers `N ≥ d`. So they vanish identically, and `D O_{F_d}` is exact as a trace polynomial for every `N`. This remains true for `N×N` matrices. ∎

*Proof of (b).* `D` is a derivation of the tree cohomology by Proposition 5 of [descent.md](descent.md). For `2k` ghosts with `2k` derivatives a source has `2k-1` ghosts with at least one derivative each, so `m = 0` in the argument for (c) in §2, and an exact tree class vanishes on `h`. Now let `b ≤ N-k`. For `k = 1` the claim is Theorem I (b). For `k ≥ 2` the first correction to `X̃_b(q_i) = q_i^b` on the locus of the corollary has degree `N-k+1`. So the products of `k` bilinears are the monomial symmetric functions of `q_1, …, q_k`, up to factors, and they span `C[q_1,…,q_k]^{S_k}/(h_{N-k})` in this degree. ∎

The step from `d ≤ N` to all `N` was found by the instance that read the proof. In particular `p^wq^w` with `w = b+k ≤ N` is covered completely. [check_lift.py](check_lift.py) computes the page directly for SU(3) and SU(4) and finds there exactly these classes with an even number of ghosts. With `--long` it does the same for SU(4) at `w = 5 > N`. There the classes are one with two, one with four and one with six ghosts, as (5) says.

[check_ghosts.py](check_ghosts.py) tests (7) from the charge at random rational points, the formula for `∇_jp_r`, and the final count for SU(3) to SU(6). [check_exponents.py](check_exponents.py) found the same numbers earlier with `D` itself on all Weyl-invariant words, for SU(2) with `b ≤ 8`, SU(3) with `b ≤ 9`, SU(4) with `b ≤ 8, 10, 7` for `k = 1, 2, 3` and SU(5) with `b ≤ 7, 6, 4`. For example, SU(4) with four ghosts has `1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3` closed words for `b = 0, …, 10`.

* For `k = 1` this is Theorem I (b) for SU(N) again. For `k = N-1` every invariant polynomial `P` gives a closed word `P(β)Π_aγ_1^aγ_2^a`, and (5) becomes `1/Π_{i=2}^N(1-t^i)`.
* `N → ∞` gives `1/((1-t)⋯(1-t^k))`. This counts the products of `k` free bilinears, the known planar result.
* As in (c), none of these classes can be exact at any loop order.

For SU(3) this is the complete list of the classes with even `r ≤ 4` in the table of su3.md.

**Related work.** The equations (7) for `k = 1` and the coordinates `w_i` are those of the almost dual Frobenius manifold of type A, B. Dubrovin, [math/0307374](https://arxiv.org/abs/math/0307374). The step from `k = 1` to general `k` and the count I did not find in the literature, after a short search.

## 5. Comparison with the index

At the weight `p^wq^w` a word of §4 has `b = w-k`. So (5) gives `A_N(w) = Σ_k [t^{w-k}] G_{N,k}(t)` even classes, provided that the closed words are combinations of products of bilinears (Proposition K (b)). The signed number of all classes is the index. It is the number of `N`-cores of size `w`, partitions without a hook of length `N`:

    Σ_w I_N(w) x^w = Π_{n≥1} (1-x^{Nn})^N/(1-x^n),        x = pq.                                               (10)

This follows from the Macdonald identities, Y. Lü, [arXiv:2511.08468](https://arxiv.org/abs/2511.08468). The check confirms it as a constant term for small `N` and `w`. For SU(2) it is the sum in localization.md §4, and for SU(3) the index column of su3.md.

(5) counts words on the Cartan subalgebra and (10) is a sum over all operators. The comparison shows which other classes are needed. For `2 ≤ N ≤ 24`:

| `w` | `A_N(w) - I_N(w)` | |
|---|---|---|
| `≤ N+1` | 0 | |
| `N+2` | 1 | `N ≥ 3` |
| `N+3` | 2 | `N ≥ 4` |

So the words of §4 account for the index through `w = N+1`, for `w ≤ N` without a proviso, and at `w = N+2` the index requires at least one class with an odd number of ghosts. For SU(3) this is the class `X_7` of su3.md.

This is again the place where instantons need it. One instanton lowers `w` by `N`. Apart from the powers of `S` there is one class at `w = 2`, `O_{F_3}`, and there are two at `w = 3`, `O_{F_4}` and `S·O_{F_3}`, for large enough `N`. The index requires one odd class above the first and two above the others. For larger `w` the numbers are no longer equal: for large `N` the difference is 5 at `w = N+4`, with four unwanted classes at `w = 4`.

## 6. What is not shown

* The analogue of Theorem J for the exceptional groups, and formula (12) for `D_n`.
* That products of `k` bilinears span the closed words of SU(N) in all degrees. Where they do, all closed words come from classes in full colour.
* The odd classes for `N ≥ 4`, except through the index and, at `w = N+2`, by Proposition G' of su3.md for the tree cohomology. For SU(4) it has nine ghosts. Their number of ghosts should be `2N+1` at `w = N+2`, by (3) of su3.md for general `N`.
* Whether the `O_F` stay closed beyond one loop, for general `N`.

## 7. Types B, C and D

**Theorem L.** *Let `g` be of type `B_n`, `C_n` with `n ≥ 2` or `D_n` with `n ≥ 3`, and `1 ≤ k ≤ n`. Count the closed words with `2k` ghosts on the Cartan subalgebra as in §4, by the number of letters `b`.*
*(a) For `B_n` and `C_n` the generating function is*

    1 / ( (1-t²)(1-t⁴)⋯(1-t^{2k}) ).                                                                         (11)

*(b) For `D_n` this counts the closed words that are also invariant under the reflection `β_n → -β_n`, `γ_n → -γ_n`.*

So for `SO(2n+1)` and `Sp(2n)` the number does not depend on `n ≥ k`. There is no correction at finite `n` like the factor `(1-t^{N-k})/(1-t^N)` of SU(N).

*Proof.* Take the roots `e_a ± e_b` and `√m e_a` with `m = 1` for `B_n`, `m = 4` for `C_n` and `m = 0` for `D_n`. Put `r = m-2`,

    Λ(y) = y^{r/2} Λ_0(y),     Λ_0(y) = Π_a(y-β_a²),     Q(y) = yΛ_0'(y) + (r/2)Λ_0(y).

`Q` has degree `n`. Let `y_1, …, y_n` be its zeros, the critical points of `Λ`, `w_i = Λ(y_i)` and `V_i = y_iΛ''(y_i)`. The steps are those of §4.

*Coordinates.* From `Λ_0(β_a²) = 0` one gets `∂β_a/∂w_i = β_a/(2(y_i-β_a²)V_i)`. These vectors are orthogonal, because `Σ_a 1/(y_i-β_a²) = -r/(2y_i)`. They are eigenvectors of `c_g` with the eigenvalue `-2β_g/(y_i-β_g²)`; for the component `g` this holds only for `r = m-2`. Steps 2 and 3 use only this, with

    A_ij = (y_i+y_j) / (2(y_i-y_j)²V_j),        ∇_j = V_j∂/∂w_j,
    ∇_jy_i = -y_i/(y_i-y_j)   (i ≠ j),          ∇_jy_j = -r/2 - Σ_{i≠j} y_j/(y_j-y_i).

*Polynomials.* The `y_i` are the eigenvalues of the matrix `diag(β_a²) - ββ^T/(n+r/2)`, with the eigenvectors `(β_a/(y_i-β_a²))_a`. So polynomials `g(y_I; y_J)`, symmetric in both sets, give polynomial words. For `B_n` and `C_n` the numbers `j+r/2`, `0 ≤ j ≤ n`, are not zero, so `Λ_0` is determined by `Q`, and the invariants are all symmetric polynomials in the `y_i`. By the argument of step 4 there are no other words of the required form, and with `m' = n-k`

    M(t) = 1 / ( Π_{i=1}^k(1-t^{2i}) Π_{i=1}^{m'}(1-t^{2i}) ).

For `D_n` the coefficient of `y` in `Q` vanishes, so `e_{n-1}(y) = 0`, and that of `Λ_0` is a free variable of degree `2n-2`. The two changes cancel in `M(t)`. The ring `C[y]/(e_{n-1})` is normal, because the hypersurface is singular only where three `y_i` vanish.

*Counting.* `𝔅_jg = ∇_jg - Σ_{i∈I}(y_i+y_j)(s_ijg-g)/(2(y_i-y_j)²)` is a polynomial, since the poles at `y_i = y_j` cancel. For `p_a = Σ_iy_i^a`

    ∇_jp_a = -a ( (n-a+r/2) y_j^{a-1} + Σ_{s=1}^{a-1} p_s y_j^{a-1-s} ),        a = 1, …, m'.

The first coefficient is at least `k+r/2`. It is positive for `B_n`, `C_n`, and for `D_n` with `k ≥ 2`. Then `M = W ⊗ C[p_1,…,p_{m'}]` as in step 5, and `W(t)` is (11). For `D_n` and `k = 1` the statement is Theorem I (b). ∎

**The other words for `D_n`.** There the words that change sign under the reflection remain, for example those with the Pfaffian. For `k = n` every invariant word is closed, and their generating function is `t^n/Π_{i=1}^n(1-t^{2i})`. For `k = 1` it is `t^{n-2}/(1-t^{2n-2})` by Theorem I. For `k < n` all computed cases agree with

    t^{n-2} / ( (1-t^{2n-2}) (1-t²)(1-t⁴)⋯(1-t^{2k-2}) ),                                                    (12)

the number of products of one bilinear of this kind with `k-1` of the others. I have not proved (12) for `2 ≤ k < n`, except for `n = 3`, where it follows from Theorem J with `D_3 = A_3`. The proof above does not apply, because the `𝔅_j` do not preserve the polynomial words of this kind.

[check_bcd.py](check_bcd.py) counts the closed words from the charge itself, by linear algebra on all invariant words of the scalar form, without a step of this proof. It agrees with (11) and (12) for `B_n`, `C_n` with `n ≤ 4`, `D_3`, `D_4` and `D_5`, for the `k` and `b` listed there. Whether products of bilinears span these words, and whether the words lift to full colour, is not examined here.
