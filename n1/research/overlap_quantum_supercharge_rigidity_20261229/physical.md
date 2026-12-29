# The physical charge on separated fields through dimension sixteen

Status: conditional on the field comparison of [#1098](../overlap_adjoint_20261205/reduced_differential_20261228/First.md), on [Product §1](../overlap_adjoint_20261205/reduced_differential_20261228/Product.md), [Incoming](../overlap_adjoint_20261205/current_rays_20261228/Incoming.md) and [Scale](../overlap_adjoint_20261205/current_rays_20261228/Scale.md), and on their November inputs. No new estimate for the overlap measure is proved here. What is new is a finite exact calculation and what follows from it. A separate instance of the same model read this note critically and recomputed all ranks through `N = 14` with its own programs. Its corrections are included. `N = 15, 16` were added afterwards with a faster program, which reproduces the smaller cases. A review by a different model family is pending.

The question left open in [lattice.md](lattice.md) was whether the charge of the lattice theory is the complete formula of [action.md](action.md), and there the answer needed four structural assumptions about composites. This note gives an answer that does not use them.
It is weaker in three respects. It determines the charge only up to a linear change of basis, only on the associated graded, and only for `N ≤ 16`. In particular it does not test the coefficients of the higher loops, see the remark after Theorem 7.

## 1. What is taken from the repository

All of this is due to Shaoyang Guo's packets [reduced differential](../overlap_adjoint_20261205/reduced_differential_20261228/README.md) and [current rays](../overlap_adjoint_20261205/current_rays_20261228/README.md), with the hypotheses stated there. I have read these proofs and use them as input. I did not check their analytic estimates again.

`U` is the space of separated gauge-invariant fields modulo null fields and constants, `q` the physical charge, `n` the left weight, `w` the dimension. `q` preserves the filtration by `β = w+n`. Pass to one graded piece `β = 3N/2`. After the free pairs of
the other letters are cancelled, the physical complex becomes `(A_N, T_l)` for every large normalization level `l`. Fix once and for all one filtration cutoff `L ≥ 16` of First §1 and the complements of First §2. The maps and numbers below depend on this choice. Here `A_N` is the space of invariant words in the jets of `b` and `∂c` with `w_1+w_2 = N` in the bidegree of [cohomology.md](cohomology.md). It is graded by the ghost number `r`, and
`2n = N-r`, `w = N+r/2`.

* **(a)** `T_l = s_l (δ + o(1))` with numbers `s_l ≠ 0`, `s_l → 0`. The operator `δ` is the tree charge `d_0`. This is First, Theorem 1, for every `N ≤ L`, with `s_l = -ζ_l`.
* **(b)** A *list* is a monomial in formal derivatives of `S = c_1·c_2`, `J_i = c_i·b`, `B = b·b`. `E` evaluates it as a word and `D` is the odd derivation of lists

      D S = 0,     D J_i = ∂_i S,     D B = 2(∂_2 J_1 - ∂_1 J_2).                                              (1)

  `D` commutes with the formal `∂_i`. For every list `F` there are vectors `v_l → EF` in `A_N` with `T_l v_l / α_l → E D F` (Incoming (I3)–(I5)). The numbers `α_l ≠ 0` do not depend on `F`, and `α_l/s_l → 0`. The factor 2 in (1) is the [two-product test](../overlap_adjoint_20261205/current_rays_20261228/Scale.md).

The [rank comparison](../overlap_adjoint_20261205/current_rays_20261228/Incoming.md) of these two scales was used there at `N = 28`, `r = 10` and at `N = 8`, `r = 1`. Below it is applied to every word with `N ≤ 16`.

## 2. The triangle is the same derivation

Let `H = H(A_N, d_0)`. All `EF` are `d_0`-closed.

**Lemma 6.** On `H` the triangle acts by `d_1 [EF] = c [E D F]`, with one number `c ≠ 0` that depends only on the normalization of the letters (`c = 1` in the units of action.md, `c = -1` in the code, whose bracket differs by a factor `i`). In particular `[EF] ↦ [EDF]` is well defined on the span of the `[EF]`.

*Proof.* By [Proposition 5 of descent.md](descent.md) there is a bilinear `P_1` with `d_1(XY) - d_1(X)Y - (-1)^{|X|}X d_1(Y) = -(d_0 P_1(X,Y) - P_1(d_0X,Y) - (-1)^{|X|}P_1(X,d_0Y))`. For closed `X, Y` the right side is exact. So `d_1` is a derivation of `H`, and it commutes
with `∂_i`. The values on `S, J_i, B` are `c` times (1). ∎

The ratio 2 that Scale.md finds for the physical charge is therefore the ratio of the triangle. By itself this does not exclude `X'`, since on the generators `X'` is proportional to `d_1` as well. The derivation property on products does.

## 3. The calculation

For each bidegree with `N ≤ 16` and each `r` let

    h_r = dim H^r,     g_r = dim span [EF] with r ghosts,     i_r = dim span [EDF] in H^r.

**Result.** `g_r = h_r` in all cases, so the lists generate the tree cohomology. And `h_r - i_r - i_{r+1}` is zero except for

| `(w_1,w_2)` | `r` | `n` | `w` | |
|---|---|---|---|---|
| (1,1) | 2 | 0 | 3 | `S`, the gaugino bilinear |
| (3,3) | 2 | 2 | 7 | `X = J_1J_2 - ½ S B` |
| (5,5) | 2 | 4 | 11 | `C_4` of arXiv:2306.01039 |
| (5,5) | 5 | 5/2 | 25/2 | `Y`, the partner found there |
| (6,6) | 4 | 4 | 14 | the term `p⁶q⁶` of the index |
| (7,7) | 2 | 6 | 15 | `C_6` |
| (7,7) | 5 | 9/2 | 33/2 | its partner |
| (8,8) | 4 | 6 | 18 | beyond the range computed there |
| (8,8) | 7 | 9/2 | 39/2 | conjectured in arXiv:2306.01039 §8.2, a possible partner of (6,6) |

where the value is one. Through `N = 14` the classes are those that arXiv:2306.01039 finds on the one-loop page. [localization.md](localization.md) explains the pattern: the classes come from the theory with SU(2) broken to U(1). The complete formal charge `d(h)` has the same cohomology for `N ≤ 16`, by the argument for the formal family in the proof of Theorem 7, which uses neither (a) nor (b). This agrees with the bidegrees computed directly in [cohomology.md](cohomology.md).

Two programs were used. [check_physical.py](check_physical.py) works with all words of a bidegree, for `N ≤ 14`. [check_highest.py](check_highest.py) works with colour singlets that are highest weight vectors of the dotted rotations, for `N ≤ 16`. It counts each multiplet once and also checks the index. Both agree where they overlap.

The ranks are computed modulo one prime. A rank modulo a prime is a lower bound for the rational rank, and the dimension of `A_N^r` is exact. The two facts used below are lower bounds on ranks (for `d_0` together with the columns `EDF`, and for `d_0` together with the `EF`). The first program takes the rank on colour weight 0 minus the rank on colour weight 1. The second solves for the invariants modulo `p`. Both give the rank on invariants modulo `p`, because all weights are far below `p` and the representations are completely reducible. Finally `g_r = h_r` modulo `p`, together with `rank d_0^{r-1} + rank d_0^r ≤ dim`, makes the ranks of `d_0` exact, and the zeros next to each class of the table then make the ranks of the `EDF` exact. So nothing depends on the choice of the prime.

## 4. The charge up to a change of basis

**Theorem 7.** Assume (a) and (b). Let `N ≤ 16` and `d(h) = d_0 + h d_1 + h² d_2 + …` the complete charge. There are numbers `h_l → 0`, `h_l ≠ 0`, and linear maps `G_l → 1` on `A_N` that preserve `r` and commute with the dotted rotations, with

    T_l = s_l G_l d(h_l) G_l^{-1}          for all large l.                                                     (2)

The numbers `h_l` do not depend on `N`. A field of dimension `w` has `n ≤ w/2`, so `N ≤ w`. So on the associated graded of all separated fields of dimension at most sixteen, with any number of letters and derivatives, the physical charge is equivalent to the complete charge, up to
its size and by a linear change of basis that tends to the identity.

**What (2) does not say.** The proof uses `d_2, d_3, …` only through `d(h)² = 0`. Let `D̂` be the action of the triangle on `H`, extended by zero to a complement as in the proof. Then `d_0 + c h D̂` also squares to zero, and (2) holds equally with it in place of `d(h)`. No rate is known for `G_l → 1` compared with `h_l`, so no matrix element of order `h_l` is fixed either. What (2) contains is the tree charge, the action of the triangle on `H`, and all ranks. It is compatible with the higher loops and does not test them.

*Proof.* Split `A_N = d_0V ⊕ H ⊕ V` with `d_0` injective on `V`, compatibly with the rotations. Let `D̂` be the map `[EF] ↦ [EDF]` on `H` of Lemma 6, defined on all of `H` because the lists generate. We show for both families

    t = s·g (d_0 + (α/s) τ) g^{-1},      g → 1,   τ: H → H,   τ → D̂,   τ² = 0.                                  (3)

By (a) and the perturbation lemma, `T_l/s_l = g_l(d_0 + θ_l)g_l^{-1}` with `g_l → 1` and `θ_l: H → H`, `θ_l² = 0`, `θ_l → 0`. Put `τ_l = (s_l/α_l) θ_l`. For a list `F` the vectors `u_l = g_l^{-1}v_l` tend to `EF`, and `(s_l d_0 + α_l τ_l)u_l/α_l` tends to `EDF`. Project to `H`, where `d_0` contributes nothing:
`τ_l (u_l)_H → [EDF]` and `(u_l)_H → [EF]`. Choose lists whose classes are a basis of `H`. Then `τ_l → D̂`. For the formal family `d(h)` take `s = 1`, `α = ch`, and `v = EF` corrected at first order: `d(h)EF = h d_1EF + O(h²)`, and by Lemma 6 `d_1 EF = c EDF + d_0 z`, so `v = EF - h z` works.

Next, `D̂² = 0` as a limit, `rank τ_l ≥ rank D̂` in each degree for large `l`, and `rank τ^{r-1} + rank τ^r ≤ h_r`. By §3 the number `h_r - i_r - i_{r+1}` is the dimension of the cohomology of `D̂` at `r`, and it is nonzero in no two neighbouring degrees. So for each arrow
`H^r → H^{r+1}` one of the two ends has no cohomology, and there the inequality fixes both ranks. Hence `τ_l` and `D̂` have the same ranks. The differentials on `H` with given ranks form one orbit of the group of graded linear maps, and the map from the group to the orbit has continuous local sections. So `τ_l = k_l D̂ k_l^{-1}` with
`k_l → 1`, and `τ_l` in (3) can be replaced by `D̂`. The same holds for the formal family. Compare the two at `c h_l = α_l/s_l`. All steps can be done equivariantly, on each isotypic component. ∎

**Corollary 8.** The cohomology of `q` on the associated graded of `U` at `N ≤ 16` has dimension one at the nine places of the table and is zero elsewhere. All nine classes are scalars of the dotted rotations.

This uses no expansion in the coupling, no bound on the number of letters that the charge touches, and no statement about coincident products. `h_l` is small because of (a) and (b), not by assumption.

## 5. Beyond the associated graded

The charge can also lower `N`. The left weight and the charge modulo four leave only the outputs

    (N, r) → (N-4s, r+1-4s),      s ≥ 0,                                                                     (4)

which lower the dimension by `6s`. These are the places for `Λ^{6s}`, that is, for instanton effects.

**Theorem 9.** Assume (a) for all `N`, (b) for `N ≤ 16`, and the filtered cancellation of First §2, where (4) is shown to list the only outputs and where the complex is finite at each filtration bound. Consider all separated fields of left weight `n ≤ 4`, of **every** dimension. Modulo `q`-exact fields, the `q`-closed ones are spanned by

* `S`, at `n = 0`, which is not exact, and
* either nothing else for `n ≤ 7/2`, or one class `X` at `n = 2` and one class `Y` at `n = 5/2`, and
* at `n = 4` at most two classes, `C_4` with `(N,r) = (10,2)` and `Z` with `(N,r) = (12,4)`. Each of them is closed, and it is exact if and only if one matrix element from `(14,5)`, respectively from `(16,7)`, is not zero.

The second alternative in the second item holds exactly when `Y` can be completed to a closed field, that is, when the one possible matrix element `q Y = κ X`, with `X` of dimension 7 and `qY` of dimension 13, vanishes.

*Proof.* The bound `H^r_h(d_0; j) = 0` for `j < c(r)` of [Rays](../overlap_adjoint_20261205/current_rays_20261228/RAYS.md), with `c(r) = 1,2,4,6,8,11,14,…`, and `j ≤ N = 2n+r` give `c(r)-r ≤ 2n`. For `2n ≤ 8` this means `r ≤ 7` and `N ≤ 15`. So Corollary 8 covers every dimension at these weights. Negative `n` is
excluded because `c(r) ≥ r`. At a filtration bound the complex is finite, and the spectral sequence of the filtration starts with Corollary 8 and has the differentials (4) with `s ≥ 1`. The entries that are left at these weights are `(N,r) = (2,2), (6,2), (10,5), (10,2), (12,4)`, and among them only
`(10,5) → (6,2)` is of the form (4). The targets of `(10,2)` and `(12,4)` have negative `r` or are absent, so these two are closed. A source lies one half higher in `n`. That gives `n = 1/2` for `S`, `n = 5/2` for `X` and `n = 3` for `Y`, where nothing else is left. For `C_4` and `Z` it is `n = 9/2`. By (4) and the ray bound, `c(r)-r ≤ 9`, a source has `N = 10+4s` and `r = 1+4s`, or `N = 12+4s` and `r = 3+4s`, with `r ≤ 8`, so `N ≤ 16`. In this range only `(14,5)` and `(16,7)` are left. The union over filtration bounds is exact. ∎

So a closed field of left weight 1/2, 1, 3/2, 3 or 7/2 is exact, whatever its dimension, and so is one of weight 4 up to two scalars. The first question about the charge that the loop formula does not answer is whether `κ` vanishes. Its value depends on the normalization of `X` and `Y`. The pairing of the classes at `p³q³` and `p⁵q⁵` by one instanton is already proposed in arXiv:2306.01039, eq. (164), as a conjecture, and the authors expect that instantons remove everything except the chiral ring. [condensate.md](condensate.md) derives `κ ≠ 0` from `ξ ≠ 0`, where `ξ` is
the constant in the ring relation `φφ = ξ + qY_r`. That derivation also rests on an extension of the expansion theorem (Lemma 11 there) whose proof is only indicated.

## 6. Why so little survives

Without relations the lists form a free graded commutative algebra on the jets of `B, J_i, S`. The complex (1) of generators, `B → J_1, J_2 → S` over `C[∂_1,∂_2]`, is the Koszul complex, whose cohomology is the undifferentiated `S`. So the cohomology of `D` on free lists is `C[S]`.
All other surviving classes measure relations between products. Let `R` be the lists that evaluate to zero in `H`. The exact sequence of `R → lists → H` sends each surviving class other than `S` at `(w_1,w_2;r)` injectively to a class of `R` at `(w_1,w_2;r+1)`. The only other classes of `R` are the powers `S^k`, `k ≥ 2`, which are zero in `H`:

* `X` comes from `SJ_i = 0`, since `D X = ∂_1(SJ_2) - ∂_2(SJ_1)`.
* `Y` comes from a relation between three `S` with four derivatives. In Taylor coefficients it is dual to the polynomial `((z_1-z_3)∧(z_2-z_3))²`. The products `(S²)_a S_c` span 7 of the 8 cubic monomials at `(5,5)`, and all seven are `D` of lists that evaluate to zero. The eighth is a new relation, not in the ideal of `S²`.

`S² = 0` itself is the tree form of the relation `φφ = ξ + qY_r` in the [chiral ring note](../overlap_adjoint_20261205/overlap_chiral_ring_relation_dec27.md), which leaves `ξ` open.

## 7. What remains between this and "the lattice charge is the formula"

* Equation (2) does not test the coefficients of the higher loops. It holds on the associated graded and up to `G_l`, which is only known to be linear, to commute with rotations and to tend to one. It is not shown to respect translations or products between different `N`. The assumptions (G), (C), (N), (S) of [lattice.md](lattice.md) are what a statement for single coefficients would need.
* The value of `κ`, the elements from `(14,5)` to `(10,2)` and from `(16,7)` to `(12,4)`, and further elements of type (4) for larger `N`.
* Products at coincident points and the full algebra of the four charges are not addressed.
* The range `N ≤ 16` is a limit of the calculation. For larger `N` the argument works wherever the lists generate and the remaining classes are not neighbours.

No mass gap, no grade change and no statement about a different regulator is claimed.
