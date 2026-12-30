# SO and Sp: which words with several gauginos survive

Status: formal theory only. This note continues [exponents.md](exponents.md) and uses its notation and its §4. Theorem L, Proposition M and Proposition N are written proofs, and so is Proposition O (a), with one small matrix rank by machine. Proposition O (b) and Proposition P use ranks modulo a prime for `Sp(4)`. Formula (2) for the Pfaffian words of `SO(2n)` is proved for `k ≤ 2` and `k = n-1`, and in general as a lower bound. Two other instances of the same model read this note. They found no error in the results, closed three gaps in the case `D_n`, found the proofs for (2), and corrected §5. The GPT-family [review of #1914](PR1914_INDEPENDENT_SCIENTIFIC_REVIEW.md) read the first version. It accepts Theorem L and Propositions L' and M, and Proposition N conditional on the exact form of the homology theorem behind it, for which see step 1 of Proposition K and the [relative cyclic clarification](np-twist-pr1914-stable-relative-cyclic-augmentation-and-dihedral-trace-bridge-dec30.md). The present §5 with Proposition O has been independently reviewed for the protected tree witness and narrow stable single-trace claim, for `Sp(4)` and `Sp(6)`; see [independent audit](PR1914_SP_INDEPENDENT_REVIEW.md). The proof of (a) for all `n` and Proposition P are later than that review. Author: Claude (Anthropic, Opus 5.6).

## 1. The count

**Theorem L.** *Let `g` be of type `B_n`, `C_n` with `n ≥ 2` or `D_n` with `n ≥ 3`, and `1 ≤ k ≤ n`. Count the closed words with `2k` ghosts on the Cartan subalgebra as in exponents.md §4, by the number of letters `b`.*
*(a) For `B_n` and `C_n` the generating function is*

    1 / ( (1-t²)(1-t⁴)⋯(1-t^{2k}) ).                                                                         (1)

*(b) For `D_n` this counts the closed words that are also invariant under the reflection `β_n → -β_n`, `γ_n → -γ_n`.*

So the number does not depend on `n ≥ k`. There is no correction at finite `n` like the factor `(1-t^{N-k})/(1-t^N)` of SU(N).

*Proof.* Take the roots `e_a ± e_b` and `√m e_a` with `m = 1` for `B_n`, `m = 4` for `C_n` and `m = 0` for `D_n`. Put `r = m-2`,

    Λ(y) = y^{r/2} Λ_0(y),     Λ_0(y) = Π_a(y-β_a²),     Q(y) = yΛ_0'(y) + (r/2)Λ_0(y).

`Q` has degree `n`. Let `y_1, …, y_n` be its zeros, the critical points of `Λ`, `w_i = Λ(y_i)` and `V_i = y_iΛ''(y_i)`. At generic points the `y_i` are different and not zero, and `w_i ≠ 0`. The steps are those of exponents.md §4.

*Coordinates.* From `Λ_0(β_a²) = 0` one gets `∂β_a/∂w_i = β_a/(2(y_i-β_a²)V_i)`. These vectors are orthogonal, because `Σ_a 1/(y_i-β_a²) = -r/(2y_i)`. They are eigenvectors of `c_g` with the eigenvalue `-2β_g/(y_i-β_g²)`. For the component `g` this needs `r = m-2`. Steps 2 and 3 use only this, with

    A_ij = (y_i+y_j) / (2(y_i-y_j)²V_j),        ∇_j = V_j∂/∂w_j,
    ∇_jy_i = -y_i/(y_i-y_j)   (i ≠ j),          ∇_jy_j = -r/2 - Σ_{i≠j} y_j/(y_j-y_i).

*Polynomials.* The `y_i` are the eigenvalues of the matrix `diag(β_a²) - ββ^T/(n+r/2)`, with the eigenvectors `(β_a/(y_i-β_a²))_a`. So polynomials `g(y_I; y_J)`, symmetric in both sets, give polynomial words. For `B_n` and `C_n` the numbers `j+r/2`, `0 ≤ j ≤ n`, are not zero, so `Λ_0` is determined by `Q`, and the invariants are all symmetric polynomials in the `y_i`. By the argument of step 4 there are no other words of the required form. With `m' = n-k`

    M(t) = 1 / ( Π_{i=1}^k(1-t^{2i}) Π_{i=1}^{m'}(1-t^{2i}) ).

For `D_n` the coefficient of `y` in `Q` vanishes, so `e_{n-1}(y) = 0`. The coefficient of `y` in `Λ_0` is a free variable `c'` of degree `2n-2`. The two changes cancel in `M(t)`. The ring `C[y]/(e_{n-1})` is normal, because the hypersurface is singular only where three `y_i` vanish. The formulas above give `∇_je_{n-1} = 0` identically, so the operators act on the quotient, and `∇_jΛ_0 = Q(y)/(y-y_j)`, so `∇_jc' = (-1)^n(n-1)e_{n-2}(y without y_j)` is a polynomial.

*Counting.* `𝔅_jg = ∇_jg - Σ_{i∈I}(y_i+y_j)(s_ijg-g)/(2(y_i-y_j)²)` is a polynomial, since the poles at `y_i = y_j` cancel. For `p_a = Σ_iy_i^a`

    ∇_jp_a = -a ( (n-a+r/2) y_j^{a-1} + Σ_{s=1}^{a-1} p_s y_j^{a-1-s} ),        a = 1, …, m'.

The first coefficient is at least `k+r/2`. It is positive for `B_n`, `C_n`, and for `D_n` with `k ≥ 2`. Then `M = W ⊗ C[p_1,…,p_{m'}]` as in step 5, and `W(t)` is (1). For `D_n` and `k = 1` use `c'` in place of `p_{n-1}`. It has the same degree, and the coefficient of `y_j^{n-2}` in `∇_jc'` is `±(n-1)`. ∎

## 2. Pfaffian words of SO(2n)

The other words of `D_n` change sign under the reflection. For `k = n` every invariant word is closed, and the generating function is `t^n/Π_{i=1}^n(1-t^{2i})`.

**Proposition L'.** *Let `1 ≤ k < n`. The number of closed words of `D_n` with `2k` ghosts that are odd under the reflection is at least the coefficient of `t^b` in*

    t^{n-2} / ( (1-t^{2n-2}) (1-t²)(1-t⁴)⋯(1-t^{2k-2}) ).                                                    (2)

*It is equal for `k = 1, 2, n-1`, and for every `k` if `b < 3n-2k`.*

This is the number of products of one Pfaffian bilinear with `k-1` others, counted without relations.

*Proof.* Let `m = n-k`, `π = Πβ_a`, so `π² = -(n-1)e_n(y)` and `∇_jπ = π/(2y_j)`. Let `A = C[y,c']/(e_{n-1})`, `M⁺` its invariants under the permutations of `I` and of `J`, and `q = Σ_{i∈I}1/y_i = -Σ_{j∈J}1/y_j`.

*The words* are `πR` with `R ∈ M⁻ = M⁺ + qM⁺`. The square of a component is in `A`, and `e_n` vanishes to second order on the divisors `P_ij = {y_i = y_j = 0}` and nowhere else. So `R` has at most a simple pole there, `e_nR` lies in the ideal of the products of `n-1` of the `y`, and symmetrization gives the claim. Conversely the `-π/y_i` are the eigenvalues of the second derivatives of `π`. The map `ℓ(α+βq) = β` at `y_1 = y_2 = 0`, `1 ∈ I`, `2 ∈ J`, gives an exact sequence `0 → M⁺ → M⁻ → M^C[c'] → 0`, where `M^C` is the module of type `C_{n-2}` for `k-1` indices in the variables `y_3, …, y_n`.

*The equations* are `𝔅⁻_jR = 𝔅_jR + R/(2y_j) = 0`. The operators `G_s = Σ_{j∈J}y_j^s𝔅⁻_j/Π_{l∈J-j}(y_j-y_l)`, `1 ≤ s ≤ m`, preserve `M⁺` and `M⁻`, because

    𝔅⁻_j(βq) = q𝔅_jβ + ½ Σ_{i∈I} (1/y_i+1/y_j) (β-s_ijβ)/(y_i-y_j).

`G_1, …, G_{m-1}` combine to `F_b` with `[F_b,p_c] = δ_bc`, `b, c ≤ m-1`, and `F_be_n = 0`. The rest is one operator of degree zero, `θ = G_m - Σ_b(G_mp_b)F_b`. All commute. So `M^± = W_1^± ⊗ C[p_1,…,p_{m-1}]`, and the closed odd words are the kernel of `θ` on `W_1⁻`.

*Lower bound.* At `y_1 = y_2 = 0` the operators `𝔅⁻_j`, `j ≠ 2`, become those of type `C_{n-2}`, and `j = 2` drops out of `G_s`. There `θ` becomes a combination of the `m-1` operators of that type that annihilates `p_1, …, p_{m-1}`, so it is zero. Hence `θ` maps `W_1⁻` to `W_1⁺`, and in each degree its kernel has at least the dimension of `W_1⁻/W_1⁺ = W^C[c']`. By (1) for `C_{n-2}` and `k-1` this is (2). Equality holds if and only if `θ: W_1⁻ → W_1⁺` is onto. This is so if `θ` is injective on `W_1⁺`.

*`k = n-1`.* Now `1/y_j = -q`, so `𝔅⁻_j` preserves `M⁻` and is a multiple of `∂/∂p_1`. So the number is `(1-t²)M⁻(t)`, which is (2).

*`b < 3n-2k`.* On `M⁺` one has `θ = θ_0 + ½` with `θ_0 = (-1)^{m-1}e_m(y_J) Σ_{j∈J}𝔅_j/Π_{l∈J-j}(y_j-y_l)`. If `θg = 0`, then `g = -2θ_0g` is divisible by `e_m(y_J)`, and `πg` has at least `n+2m` letters `b`.

*`k = 1, 2`.* Let `g ∈ W_1⁺`, `g ≠ 0` and `θg = 0`, so `𝔅_jg = -g/(2y_j)`. Take out the largest power `e_n^N`; then `𝔅_jg' = -(N+½)g'/y_j`, and some component vanishes on some `P_12` to an order `s < 2`. Let `s` be the smallest such order there.
If a component with this order has 1 or 2 in `J`, the leading terms at `P_12` give `s/2 = -(N+½)`, which is impossible. For `k = 1` this is always so.
Otherwise `k = 2` and it is `g'_{12}`. It is symmetric in `y_1 ≈ -y_2`, so `s = 0`. Its value `Y ≠ 0` at `y_1 = y_2 = 0` satisfies `∇_jY = -(N+3/2)Y/y_j` for all `j ∈ J`. So `Y² = f(c')(y_3⋯y_n)^{2N+3}`, and the order in `y_3` is even on the left and odd on the right. ∎

For `3 ≤ k ≤ n-2` and `b ≥ 3n-2k` equality is open. There `θ` is not injective on `W_1⁺`: the third power of the Pfaffian bilinear is `π e_m(y_J)`, up to a factor. The referee's count modulo a prime agrees with (2) for `D_5` with `k = 3`, `b ≤ 25`, and for `D_6`, `D_7` in smaller ranges. Such a count can only be too large, so with the lower bound it proves equality in these degrees. The program is not in the repository.

## 3. The bilinears, and words that are not products

Let `κ = 2n+r`, that is `N-2` for `SO(N)` and `2n+2` for `Sp(2n)`, and `λ(x) = Λ(x²) = x^κ + ⋯`. The surviving bilinear of degree `d = b+2`, `b` even, belongs to `F_d = Res_{x=∞} λ^{(d-1)/κ}dx`. For `D_n` there are also the residues at `x = 0` for `d-1 = (n-1)(2j+1)`, with `F = Π_aβ_a` for `j = 0`, up to a factor.

*The component of `O_F` at the critical point `y_i` is*

    X_i = -2s Res λ^s (y+y_i)/(y-y_i)² dx,        y = x²,   s = (d-1)/κ,                                     (3)

*with the same residue as in `F`. At `x = ∞` this is, up to a nonzero constant, the coefficient `X̃_b(y_i)` of `ζ^{-b-1}` in `½(1/(x(ζ)-√y_i) + 1/(x(ζ)+√y_i))`, `ζ^κ = λ(x)`.*

*Proof.* `∂_aF = -s Res λ^s·2β_a/(y-β_a²)`. Differentiate with respect to `w_i`, integrate by parts and divide by `∂β_a/∂w_i`. The terms that depend on `a` cancel. Moreover `(y+y_i)/(y-y_i)² = ½(1/(x-√y_i)² + 1/(x+√y_i)²)`, and the rest is as for (8) in exponents.md. ∎

**Proposition M.** *Let `g` be of type `C_n` or `B_n` with `n ≥ 2`. For every `2 ≤ k ≤ n` there are closed words with `2k` ghosts that are not combinations of products of `k` bilinears.*

*Proof.* By (1) there are as many closed words as products of `k` bilinears, since there is one bilinear for each even `b`. So one relation between the products is enough, and for larger `k` it can be multiplied with other bilinears. Let `x_1, …, x_κ` be the branches of `x(ζ)`, `ζ → ωζ` with `ω^κ = 1`.
*Type C.* `λ` is a polynomial, the `x_r` are all zeros of `λ-ζ^κ`, and `Σ_r1/(x_r∓√y_i) = 0` at critical points. By partial fractions `Σ_r x_r²/((x_r²-y_1)(x_r²-y_2)) = 0`, that is

    Σ_{b_1+b_2 = jκ-2} X̃_{b_1}X̃_{b_2} = 0,        j = 1, 2, … .

All coefficients are positive, so the relation is not trivial.
*Type B.* `λ = Λ_0(x²)/x`. Now `λ = ζ^κ` has one more solution `x_0`, near `x = 0`, and the sums used here still vanish over all solutions: at `a = ±√y_i` one has `Σ_r1/(x_r-a) = -1/a`, so `Σ_r x_r/(x_r²-y_i) = 0`, and `Σ_r y_i/(x_r²-y_i) = -1` for both `i`. With `X̃(ζ) = x/(x²-y_i)` for one bilinear this gives `Σ_{r≥1} x_r/(x_r²-y_i) = -x_0/(x_0²-y_i)`, and for two `Σ_{r≥1}x_r²/((x_r²-y_1)(x_r²-y_2)) = -x_0²/((x_0²-y_1)(x_0²-y_2))`. The first nonzero terms have `ζ^{-κ}` and `ζ^{-2κ}`. The first one says that `κX̃_{κ-1} = Λ_0(0)/y_i`. So the second one gives

    Σ_{b_1+b_2 = 2κ-2} X̃_{b_1}X̃_{b_2} + κX̃_{κ-1}² = 0,

again with positive coefficients. ∎

The first word with four ghosts that is not a product has `b = 2n` for `Sp(2n)` and `b = 4n-4` for `SO(2n+1)`. For `k = 2` and `b ≤ 40` the numbers of missing words are `1, 1, 2, 2, 3, 3, …`, at steps of `κ` for `C_n` and `2κ` for `B_n`. For `D_n` the products span for `k ≤ 2` in all cases computed, and not for some larger `k`. All this is in [check_span_bcd.py](check_span_bcd.py). It differs from SU(N), where no missing word was found.

## 4. Full colour

**Proposition N.** *For `SO(N)`, `N ≥ 5`, and `Sp(2n)`, `n ≥ 1`, the operators `O_{F_d}` with the residue at infinity, `d` even, have `D O_{F_d} = 0` in the tree cohomology in full colour, and so do all their products. The same holds for the Pfaffian of `SO(2n)`, `d = n`.*

*Proof.* As for Proposition K in exponents.md, with these changes. The trace polynomials are taken in antisymmetric or symplectic matrices, where a word and its reverse are equal up to the sign `(-1)^length` and the sign from the order of odd letters. The length is the number of letters `b` and `c`. So the single traces are the coinvariants of the cyclic complex under reversal, and in characteristic zero their cohomology is the corresponding part of the cyclic classes (dihedral homology, Loday and Procesi). Reversal acts on the symmetrized words, which span by step 2 there, with the sign `(-1)^length`. So exactly the traces of even length remain. [check_stable.py](check_stable.py) confirms this sign in low degrees. On the Cartan subalgebra such a class is `2Σ_af(x_a)`, `a = 1, …, n`, with linearly independent `f`. A product of `m` traces has at least `2m` letters, so the classes with `d ≤ 2n` letters are seen. The coefficients of `F_d` are polynomials in `1/κ`, and the contraction in `D` is polynomial in the size of the matrices. So the components of the class of `D O_{F_d}` are rational functions of the size, regular for `κ ≠ 0`. They vanish for all large sizes, hence always.
*Pfaffian.* `D O_F` is an invariant with `n` letters, linear in the epsilon tensor of `SO(2n)`, so all `2n` indices belong to it. It is the polarized Pfaffian of `n` antisymmetric matrices, applied to the letters. The polarized Pfaffian is seen on diagonal matrices, where it is `Σ_σΠ_ax_{σa}^{(a)}`. So it vanishes with its restriction. ∎

Whether all words of Proposition M come from classes in full colour is open. The first one does: for `Sp(4)` at `p⁶q⁶` with four ghosts and four letters `b` there are two closed words and one product, and `symplectic 4 6 6 4 5` finds two classes on the one-loop page, both seen on the Cartan subalgebra (ranks modulo a prime). Only one of the two survives the two-loop term, see §5. So is the case of the other Pfaffian bilinears.

## 5. Comparison with the index

The signed number of classes at `p^wq^w` is the index. By the Macdonald identities, used for `p` and `q`, and the orthogonality of the characters it is

    Σ_w I(w)x^w = Σ_μ x^{h^∨|μ|²/2 + ρ·μ},                                                                    (4)

with the sum over the coroot lattice and long roots of square 2. For `Sp(2n)` this is `Π_{a=1}^n Σ_{m∈Z} x^{(n+1)m²+am}`. For SU(N) it is (10) of exponents.md. Let `A(w)` be the number of closed words with `2k` ghosts and `b = w-k`, from (1) and (2).

| | `A(w) = I(w)` for | next `w` | `A - I` there |
|---|---|---|---|
| SU(N), `N ≥ 3` | `w ≤ N+1` | `N+2` | `+1` |
| `Sp(2n)`, `2 ≤ n ≤ 5` | `w ≤ n+2` | `n+3` | `-1` |
| `SO(2n+1)`, `3 ≤ n ≤ 5`, and `SO(2n)`, `4 ≤ n ≤ 6` | `w ≤ n` | `n+1` | `-1` |

For SU(N) the index requires a class with an odd number of ghosts, because all closed words at `w = N+2` come from classes (exponents.md §5). For `Sp(2n)` and `SO(N)` it requires at least one additional class with an even number of ghosts beyond the minimal-derivative closed-word roster of §1. The count `A(w)` is for that roster, not an exhaustive count of arbitrary Cartan restrictions at this index weight; a conclusion about the full Cartan restriction kernel requires that additional comparison.

* **SO(N).** An explicit Cartan-null class is `S^{n+1}` for odd `N≥7` or even `N≥8`. In the first-jet pure-ghost grade the relative tree complex is exactly the classical CDSW invariant quotient (the three quadratic supercommutators generate precisely the tree-boundary ideal). Etingof, [math/0312452](https://arxiv.org/abs/math/0312452), gives the classical relation `S^{h∨}=0` and nonvanishing below it. Since `n+1<h∨` in these cases, `S^{n+1}` is nonzero in full-colour tree cohomology but its exterior degree exceeds the Cartan rank capacity. The formal fan vanishes on all-ghost words and the incoming positive-loop source has too few derivative slots. See [independent minimal-jet identification](np-twist-actual-minimal-jet-tree-CDSW-condensate-SO-witness-dec30.md) for the exact grade, proof, and primary citation. This is formal perturbative non-exactness, not a physical lattice or instanton statement.
* **Sp(2n).** Here `S^{n+1}` is exact at tree level: E. Witten, [hep-th/0302194](https://arxiv.org/abs/hep-th/0302194). So the class at `w = n+3 = h^∨+2` is something else. For every `n ≥ 2` a class of this weight is found next, at tree level.

**Proposition O.** *(a) For every `n ≥ 2` the tree cohomology of `Sp(2n)` at `p^{n+3}q^{n+3}` contains a rotation scalar with one letter `b` and an even number of ghosts. It is not a polynomial in the stable single-trace classes, the traces of even length in the proof of Proposition N, and it vanishes on the Cartan subalgebra.*
*(b) For `Sp(4)` there is exactly one. It has six ghosts, and no term of the charge, at any loop order, maps it to another class or another class to it.*

*Proof of (a).* By Proposition N the stable single-trace classes have an even number of letters `b` and `c`. So a polynomial in them with one letter `b` has an odd number of ghosts. The Weyl group contains `-1`, so a class with an odd number of letters vanishes on the Cartan subalgebra. It remains to show that the signed number of tree classes with one letter `b` is larger than minus the number of classes with an odd number of ghosts.

The stable single-trace classes with at most one letter `b` are the jets of `S = ε^{ij}tr ∂_ic∂_jc` and of `J_i = tr b∂_ic`. Let `P_n` be the number of scalar products of one jet of `J` and any number of jets of `S` at this weight, counted without relations.

*Step 1: at least `P_n - 2` of them are independent on the Cartan subalgebra.* There `S = Σ_as_a` and `J_i = Σ_aj_{i,a}` are sums over `n` copies, and the jets on one copy are linearly independent.
* Products with at most `n` factors are independent: the part with one factor from each of different copies is their symmetrization. Products with different numbers of factors have different numbers of letters.
* Products with `n+1` factors are `J^{(α)}S^{(β_1)}⋯S^{(β_l)}S^{n-l}`, `l ≤ 3`, with derivatives `β_i ≠ 0`. Take the part with `J` and one `S` on the first copy and one `S` on each other copy. The factor on the first copy is `S^{(β_i)}`, or one of the `n-l` factors `S`. In both cases the number of ways to distribute the other factors is `(n-l)!`, times the factorials of the multiplicities of equal `β_i`, which are the same for all entries of a row. So after division of each row the matrix does not depend on `n ≥ 4`. There are four scalar products, and this matrix has rank four on them. For `n = 2, 3` the independence is computed directly.
* There are two scalar products with `n+2` factors, `S^{n+1}ε^{ij}∂_iJ_j` and `S^nε^{ij}J_i∂_jS`, and none with more.

*Step 2: the signed number is `-(P_n-3)`.* Put `x = pq` and `φ(p,q) = 1 - (1-yx)/((1-p)(1-q))`, where `y` counts the letters `b`. The signed generating function is the average over `Sp(2n)` of `exp Σ_k φ(p^k,q^k,y^k)(p_k²+p_{2k})/(2k)`, with `p_k = tr g^k`. Write it as a Gaussian average over `t` of `E_n(t)`, the average of `exp Σ_k t_kp_k/k`, where `t_k` has the variance `kφ_k` and, for even `k`, the mean `φ_{k/2}`. By Borodin and Okounkov, in the form of Basor and Ehrhardt for `Sp(2n)`,

    E_n(t) = E_∞(t) det(1-H)_{j,l ≥ n},     H_{jl} = h_{j+l+2},     Σ_m h_mz^m = exp Σ_k t_k(z^{-k}-z^k)/k.

The term linear in `H` can be averaged in closed form. With `Z = z²`, through first order in `y`, `⟨E_∞Σh_mz^m⟩/⟨E_∞⟩` is the plethystic exponential of

    Z^{-1}(-(p+q)+yx(1+x)) + Z(x-yx(p+q)) + p+q-x-yx(1-p)(1-q).

So the coefficient of `Z^J` at `y = 0` is `x^J(1-x)(1-p²q)(1-pq²)/((1-p)(1-q))`, and with `K = 1/((1-p)(1-q))`

    signed(y⁰) / I_∞ = 1 - x^{n+1}(1-p²q)(1-pq²)K,
    signed(y¹) / I_∞ = -x(p+q)K + x^{n+1}(1-p²q)(1-pq²)K [ p+q+x(1-p-q)-x³+x(p+q)K ].                          (5)

Here `I_∞ = Π_{i,j≥1}1/(1-p^iq^j)`, and `-x(p+q)K I_∞` counts the free products. The scalar part of the second term at `p^{n+3}q^{n+3}` is `8-5 = 3`, the coefficient of `p²q²` minus that of `p³q` after multiplication by `I_∞` and division by `x^{n+1}`. It does not depend on `n`.
*The other terms do not contribute.* A minor of `H` with `s` rows has degree at least `s(2n+2)+s(s-1)` in `z`. In the average one degree costs at least the weight one, except for the factors `(1-pz_1z_2)(1-qz_1z_2)`, which save at most two for each pair. So such a term has the weight at least `s(2n+2)`, and for `s ≥ 2` this is more than `2n+6`.

So the number of classes with an even number of ghosts is at least `(P_n-2)-(P_n-3) = 1`. ∎

*Proof of (b).* Ranks modulo a prime in full colour give, for one letter `b`, two classes with three ghosts, four with five, one with six, and no others. Such numbers can only be too large. With the exact counts of (a), at least 6 with an odd number and the signed number `-5`, they are exact. A term with `m` loops maps `(r,b)` to `(r+1,b-m)`. The targets `(7,1)`, `(7,0)` and the sources `(5,1+m)`, `m ≥ 1`, have no classes at `p⁵q⁵`. ∎

**Proposition P (a representative).** *Let `n ≥ 2` and `S^{n+1} = dX`, with `d` the tree charge, and let `W_j` satisfy `dW_j = J_jS^n`. `X` is chosen as a rotation scalar and `W_j` as a doublet. Then*

    Y_n = (n+1) ε^{ij}(∂_iS) W_j - ε^{ij}J_i ∂_jX                                                                     (6)

*is closed and not exact at tree level. It is a rotation scalar with `2n+2` ghosts and one letter `b`, at `p^{n+3}q^{n+3}`. So it is a class as in Proposition O (a), and for `Sp(4)` it is the class of (b).*

*Proof.* `X` exists by [hep-th/0302194](https://arxiv.org/abs/hep-th/0302194), and it can be a scalar because the rotations act completely reducibly. The derivation `i_f` of localization.md §6 replaces `c` by `f·b`. With `dc = -c²` and `db = -[c,b]` it anticommutes with `d`: on `c` one gets `-f[c,b]-f[b,c] = 0`, and on `b` one gets `-f[b,b] = 0`. Also `i_{x_k}S = 2ε^{kj}J_j`. So a multiple of `ε^{jk}i_{x_k}X` can be taken for `W_j`. The charge of the first term in (6) is `(n+1)S^nε^{ij}(∂_iS)J_j`. That of the second is `ε^{ij}J_i∂_jS^{n+1} = (n+1)S^nε^{ij}J_i∂_jS`, which is minus the first. So `Y_n` is closed.

*`n = 2`.* [secondary.cpp](secondary.cpp) solves for `X` and `W_j` and finds that `Y_2` is not in the image of `d`. This is modulo a prime. It holds over the rational numbers, because all ranks that enter are the exact ones. The computed cohomology is zero at `X` and `W_j`, so these can be taken with denominators prime to `p`, and they are unique up to exact terms. The computed scalar cohomology at `(5,1)` has the exact dimension four, by (b). So a rational primitive of the scalar `Y_2` would give one modulo `p`.

*`n > 2`.* Restrict to the subalgebra `sp(4) ⊕ h'`, where `h'` is the Cartan subalgebra of `sp(2n-4)`. On `h'` the charge is zero, so the cohomology is `H(sp(4)) ⊗ A(h')`, and the weights of the two factors are separately conserved. Let `S = S_4 + S'`. Then `S'^{n-2}` is a nonzero multiple of the product of the `S_a` over the `n-2` copies, and `S'^{n-1} = 0`. Consider the part of `Y_n` with `b` in `sp(4)` and the weight `(pq)^{n-2}` in `h'`. One choice of `X` and `W_j` on the subalgebra is

    X = Σ_{k≥3} C(n+1,k) X_4S_4^{k-3}S'^{n+1-k},     W_j = Σ_{k≥2} C(n,k) W_{4,j}S_4^{k-2}S'^{n-k} + (terms with b in h').

It gives only `C(n+1,3) Y_2 S'^{n-2}` in this part, because `(n+1)C(n,2) = 3C(n+1,3)`. This is not exact. The true `X` and `W_j` differ from this choice by closed elements. Exact ones change `Y_n` by exact terms. The others are products of a class of `sp(4)` and an element of `A(h')`. The latter has at most as many ghosts as its weight, so the class of `sp(4)` has many ghosts for its total weight `w_1+w_2`:

| enters through | letters `b` | total weight | ghosts at least |
|---|---|---|---|
| `J_i∂_jX`, derivative on `sp(4)` | 0 | 6 | 5 |
| `J_i∂_jX`, derivative on `h'` | 0 | 7 | 6 |
| `(∂_iS)W_j`, derivative of `S_4` | 1 | 7 | 4 |
| `(∂_iS)W_j`, derivative of `S'` | 1 | 10 | 7 |

The class of `sp(4)` alone need not be a scalar. The ranks in full colour leave none in any of these places, for every splitting of the total weight into `w_1` and `w_2`. A computed zero is a true zero. ∎

The modular one-loop calculation at `p⁵q⁵` finds `O_{F_6}` and the new class, with no odd class, and index 2. The independently checked characteristic-zero conclusion here is the protected `(6,1)` class: the exact Euler and rational lower counts, together with modular upper bounds on the relevant **tree** cohomology blocks, suffice. A full characteristic-zero one-loop page upper bound requires separately verified tree ranks in the relevant blocks. See [independent protected-witness audit](PR1914_SP_INDEPENDENT_REVIEW.md). For SU(3) the class of this kind, `X_7`, has an odd number of ghosts and no letter `b`. For `n ≥ 3` I do not know whether `Y_n` is the only class of this kind, nor whether it survives the loop corrections. [check_sp.py](check_sp.py) tests the two-loop charge, compares (5) with exact counts for `n = 2, 3`, repeats step 1, checks what the proof of Proposition P needs from `Sp(4)`, and runs the full-colour program [symplectic.cpp](symplectic.cpp), which agrees with the one for SU(2) when the matrices have size 2.

**`Sp(4)` at `p⁶q⁶`.** Here the index is 0, and there are two closed words, both from classes (§4). So odd classes are required. The program `symplectic 4 6 6` gives these scalar classes, as pairs (ghosts, letters `b`), with ranks modulo a prime:

| | |
|---|---|
| tree level, `b = 0` | (4,0), (6,0), (8,0) once each |
| tree level, `b = 1` | (3,1) twice, (5,1) eight times, (7,1) twice |
| tree level, `b = 2` | (2,2) twice, (4,2) 17 times, (5,2) twice |
| tree level, `b = 3` | (1,3) twice, (3,3) 16 times, (4,3) once |
| tree level, `b ≥ 4` | (0,4) once, (2,4) nine times, (4,4) twice, (1,5) five times, (0,6) twice |
| one-loop page | (4,4) twice, (5,2) once, (7,1) once |

* *At least one class (7,1) survives at every loop order, and this is exact.* For `b = 0` and `b = 1` all computed tree classes have the same parity, and their number is the exact signed number, 3 and -12. Computed numbers can only be too large, so these are exact. The only possible target of (7,1) is (8,0), which has dimension one. The possible sources (6,2) and (6,3) have no tree classes.
* **The two-loop term from (4,4) to (5,2) is not zero.** [two_loop.cpp](two_loop.cpp) computes the charge `d_0+d_1+d_2` in full colour. Its image from (4,3) and (4,2) has rank 711, and with (4,4) it has rank 712. So one combination of the two classes (4,4) is removed together with (5,2).
* *Which one.* The class `O` with two gauginos at `p³q³` is closed at every loop order, because (3,0) has no tree class there. By the product of the formal theory (descent.md) its square is the leading term of a closed element, and nothing can remove it: the possible source (3,4) has no tree class. So the class that does not survive is the one of the closed word that is not a product, up to a multiple of `O²`.
* So `D O = 0` at one loop is not enough in general, already at `p⁶q⁶`. After two loops exactly two scalar classes remain here, `O²` and (7,1), and no further term can act between the remaining places.
* *Checks of the two-loop term.* `d² = 0` holds through two loops on six words, where single terms do not vanish. A second random seed gives the same ranks. If `d_2` is multiplied by 2, which violates `d² = 0`, the rank rises by 25 instead of 1. Modulo the prime `2^19-1` the ranks are the same.
* *The two-loop term is not zero over the rational numbers.* The tree classes in the table with `b ≥ 2`, except (5,2) and (4,3), are all seen on the Cartan subalgebra, so their numbers are exact. The signed numbers 17 and -17 then fix the other two, 2 and 1. So all ranks of `d_0` are exact. The image from (4,3) and (4,2) has at most the rank of `d_0` on both, 578 and 132, plus one for the single class (4,3), so at most 711. With (4,4) the rank is at least 712. And (4,4) has no one-loop target, since (5,3) has no tree class.
* The restrictions of (5,2) and (7,1) to the Cartan subalgebra are zero in this calculation.

[check_bcd.py](check_bcd.py) counts the closed words from the charge itself, without a step of these proofs, for `B_n`, `C_n` with `n ≤ 4`, `D_3`, `D_4` and `D_5`. [check_span_bcd.py](check_span_bcd.py) tests (3) against the second derivatives of `F`, computes the ranks of the products, and the table of this section.
