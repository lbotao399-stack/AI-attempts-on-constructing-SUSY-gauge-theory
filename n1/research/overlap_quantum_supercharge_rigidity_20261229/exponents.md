# Gaugino bilinears: one survives for each exponent of the affine algebra

Status: formal theory only. Theorem I (a), (c) are written proofs for every simple gauge algebra. Part (b) is proved here for the classical types, is known in mathematics for all types with roots of one length, and is checked by [check_exponents.py](check_exponents.py) for `G_2` and `F_4`. Formula (5) is a conjecture with checks. Another instance of the same model rederived the proofs and found no error in them. Its corrections to other statements are included. A reading by a different model family is pending.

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

So (1) is necessary for `O_F` to survive. It is also sufficient where `ρ` is injective on the tree classes with three ghosts and four derivatives. For SU(2) and SU(3) this was found in all places computed, and for SU(3) it can fail only for finitely many `b` (Theorem H of su3.md, under its assumption). With this proviso the one-loop page of SU(N) has one class of this type for each `b` with `b+1 ≢ 0 mod N`. The first degree in which nothing survives is `d = N+1`, at `p^Nq^N`. In the other degrees one combination of the invariants of degree `d` survives, and the others are lifted, from `d = 4` on. For `N → ∞` one combination survives in every degree, in agreement with the planar rule.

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

Products of the bilinears `O_F` are closed. Consider all words with `2k` ghosts, one derivative on each ghost and none on `b`. On the Cartan subalgebra of SU(N) their closed scalar combinations were computed with `D` itself, on all Weyl-invariant words. In all cases they are spanned by the products of `k` bilinears, and their number for given `b` is the coefficient of `t^b` in

    G_{N,k}(t) = (1-t^{N-k}) / ( (1-t^N) (1-t)(1-t²)⋯(1-t^k) ),        1 ≤ k ≤ N-1.                             (5)

The cases are SU(2) for `b ≤ 8`, SU(3) for `b ≤ 9`, SU(4) with `b ≤ 8, 10, 7` for `k = 1, 2, 3`, and SU(5) with `b ≤ 7, 6, 4`. For example, SU(4) with four ghosts has `1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3` closed words for `b = 0, …, 10`.

**Conjecture.** (5) holds for all `N`, `k` and `b`.

* `k = 1` is Theorem I, proved.
* `k = N-1` is easy: `P(β)Π_aγ_1^aγ_2^a` with any invariant `P`. Its variation would contain one ghost with two derivatives next to all `γ_i^a`, and there is no such scalar. (5) becomes `1/Π_{i=2}^N(1-t^i)`.
* `N → ∞` gives `1/((1-t)⋯(1-t^k))`. This counts the products of `k` free bilinears, the known planar result.
* As in (c), none of these classes can be exact at any loop order.

For SU(3) this is the complete list of the classes with even `r ≤ 4` in the table of su3.md.

## 5. Comparison with the index

At the weight `p^wq^w` a product of `k` bilinears has `b = w-k`. So (5) predicts `A_N(w) = Σ_k [t^{w-k}] G_{N,k}(t)` even classes, if closed words on the Cartan subalgebra are closed in `H`, as in §1. The signed number of all classes is the index. It is the number of `N`-cores of size `w`, partitions without a hook of length `N`:

    Σ_w I_N(w) x^w = Π_{n≥1} (1-x^{Nn})^N/(1-x^n),        x = pq.                                               (6)

This follows from the Macdonald identities, Y. Lü, [arXiv:2511.08468](https://arxiv.org/abs/2511.08468). The check confirms it as a constant term for small `N` and `w`. For SU(2) it is the sum in localization.md §4, and for SU(3) the index column of su3.md.

(5) was found from words on the Cartan subalgebra and (6) is a sum over all operators, so the comparison is a test. For `2 ≤ N ≤ 24`:

| `w` | `A_N(w) - I_N(w)` | |
|---|---|---|
| `≤ N+1` | 0 | |
| `N+2` | 1 | `N ≥ 3` |
| `N+3` | 2 | `N ≥ 4` |

So if (5) holds, with the same proviso, the products of bilinears account for the index through `w = N+1`, and at `w = N+2` the index requires at least one class with an odd number of ghosts. For SU(3) this is the class `X_7` of su3.md.

This is again the place where instantons need it. One instanton lowers `w` by `N`. Apart from the powers of `S` there is one class at `w = 2`, `O_{F_3}`, and there are two at `w = 3`, `O_{F_4}` and `S·O_{F_3}`, for large enough `N`. The index requires one odd class above the first and two above the others. For larger `w` the numbers are no longer equal: for large `N` the difference is 5 at `w = N+4`, with four unwanted classes at `w = 4`.

## 6. What is not shown

* (5) for `1 < k < N-1`, and the analogue for other gauge groups.
* The odd classes for `N ≥ 4`, except through the index. Their number of ghosts should be `2N+1` at `w = N+2`, by (3) of su3.md for general `N`.
* Whether the `O_F` stay closed beyond one loop, for general `N`.
