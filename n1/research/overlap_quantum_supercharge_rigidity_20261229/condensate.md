# A nonzero condensate constant lifts the two extra classes

Status: conditional on the same packets as [physical.md](physical.md), on the [ring note](../overlap_adjoint_20261205/overlap_chiral_ring_relation_dec27.md) and on one extension of the [expansion theorem](../overlap_adjoint_20261205/overlap_schedule_expansion_dec27.md) to unequal distances (Lemma 11), for which I give the changes in its proof and not a new
proof. No gap is claimed.

physical.md leaves one number for the fields of weight `n ≤ 7/2`: the instanton-type element `κ` in `q Y = κ X`. Here it is related to the number `ξ = ω(φ(x)φ(y))`, `x ≠ y`, of the ring note, where `φ` is the gaugino bilinear, `φ = S` in the notation of the lists.

**Corollary 12.** *If `ξ ≠ 0`, then `κ ≠ 0`. So every `q`-closed separated field of weight `n ≤ 7/2`, of any dimension, is a multiple of `φ` up to a `q`-exact field.*

`ξ > 0` is the claim of the [nonvanishing note](../mass_gap_20261227/gap_nonvanishing_dec27.md), under its own hypotheses. The idea is short. In the cohomology of `q` the field `φ` does not depend on its position. So `φ` acts on the cohomology by multiplication, and two factors give `ξ`. A class that has no partner with two more units of charge is killed by `φ`, hence by `ξ`.
The work is to show this for fields at small distances, where products are singular.

## 1. Statement

Use the notation of the ring note: `ω`, `𝒬_w`, centered fields `Ō(V;δ_x)`, words, `e = 0`. `q` is one component of the supercharge and `n` the weight that it lowers by 1/2. `K` is the group of the rotations that commute with `q`, times the torus of the weight `n`. It acts on `𝒬_w` and on `R⁴`. Let

    H = ⋃_w ker(q | 𝒬_w) / ⋃_w q𝒬_w,        H⁺ = H ⊕ C·1.

**Theorem 10.** *There is a linear map `𝖲` on `H⁺` that commutes with `K` and raises the charge by two modulo four, with `𝖲 1 = [φ]` and*

    𝖲² = ξ.                                                                                                 (1)

*For a closed `V` the class `𝖲[V]` is the limit, for `y → 0`, of the class of the short-distance expansion of `φ(y)V(0)`.*

*Proof of Corollary 12.* By Theorem 9 of physical.md the classes of weight `n ≤ 7/2` are among `1` and `φ` at `n = 0`, `X` at `n = 2` and `Y` at `n = 5/2`. `𝖲` preserves `n` and changes the number `r` of ghosts by two modulo four. `X` has `r = 2`, and there is no class at `n = 2` with `r ≡ 0`. So `𝖲[X] = 0` and `ξ[X] = 𝖲²[X] = 0`. If `ξ ≠ 0`, then `X` is exact, and the only way is `κ ≠ 0`.
Then `Y` is not closed. ∎

For all other weights (1) says that for `ξ ≠ 0` the classes of charge `c` and `c+2` have the same number at each `n`. The perturbative classes satisfy this at some weights only. `X` at `n = 2` and `Y` at `n = 5/2` have no partner. `C_4` at `(N,r) = (10,2)` and `Z` at `(12,4)` have `n = 4`, and by Theorem 9 nothing else does, so these two can be partners. For `ξ ≠ 0` either both survive or both are lifted. If they are lifted, `Z` needs a source at `(16,7)`.

*A check.* When this was first written, only the classes with `N ≤ 14` were known, and the class at `(16,7)` was an expectation. Budzik et al. (§8.2) had already conjectured such a class, `-p⁸q⁸v⁻⁹` in their notation, as a possible partner of `p⁶q⁶` under an instanton correction. The [cubic note](../overlap_adjoint_20261205/current_rays_20261228/Cubic.md) of the current-ray packet leaves one scalar open exactly there, at `r = 7`, 14 derivatives and one `b`. The calculation at `N = 16` was made afterwards. It finds exactly one class with `r = 7`, at `(8,8)` and with one `b`. [localization.md](localization.md) has the reason behind this. It shows that the source exists, and not that the element from it to `Z` is not zero.

## 2. Inputs

* **(E)** Expansion, Theorem 1. A product `A` of `k` fields at points `z+rc_i` is, beside words `W` at distances at least `δ_0`, equal to `ω(A) + Ō(D;δ_z)` with `D ∈ 𝒬_ϖ`, up to `C r^{ϖ+1-σ̄-ε'}`. The part of `D` of weight `u` is at most `C r^{u-σ̄-ε'}`. Here `σ̄` is the sum of the dimensions, `ϖ` is any order and `ε' > 0` is arbitrary.
* **(N)** Expansion, Theorem 3 and (30). Let the cluster have the distance `h` from the reflection plane, `r^{1-ε'} ≤ h`. Then the vector of the error in (E) has a norm of at most `C r^{-σ̄-ε'}(r/h)^{ϖ+1}`. The vector of `Ō(V;δ)` has a norm of at most `C h^{-u-ε'}` for `V` of weight `u`.
* **(W)** `ω((qA)W) = ∓ω(A qW)`, and `ω(qW) = 0`. The derivatives of `φ` are exact: `∂_ν φ = qΨ_ν` with `Ψ_ν ∈ 𝒬_{7/2}`, in two directions by formula (2) of the [curl note](../overlap_adjoint_20261205/overlap_curl_identity_dec27.md), which uses `r̄ ≠ 0`, and in the other two by `{q,Q_γ} ∝ d_γ` and `qφ = 0`.
* **(F)** For each `n` only finitely many places `(N,r)` have cohomology on the associated graded, since `c(r)-r ≤ 2n` in the [ray bound](../overlap_adjoint_20261205/current_rays_20261228/RAYS.md). So there is a number `C_n` such that an exact closed field of weight `n` in `𝒬_w` is `q` of a field in `𝒬_{w+C_n}`. Indeed, let `z` be a primitive. If its top part lies in a grade without cohomology at the weight of `z`, subtract some `qy` to lower the grade. This stops at the last grade with cohomology or at `w-1/2`. At `n = 0` and charge zero there is no class, and `C_0 = -1/2`.

**Lemma 11 (unequal distances).** *For given `k`, dimensions, `ϖ` and `ε'` there is `η > 0` such that (E) holds with the same exponents for all points in a ball of radius `2r` about `z` with mutual distances at least `½r^{1+η}`, with a constant that does not depend on the points.*

*Changes in the proof.* In the expansion note the size of the losses is `Ξ_q = exp λ^7`, `λ = 1+log log x_q`, and reciprocal distances up to `Ξ_q^{2/√λ}` are allowed. Put `Ξ'_q = max(Ξ_q, M_{0,q}^{η_0})` in its place, and allow reciprocal distances `σ^{-1} ≤ M_{0,q}^{2η}`. The relation (7) there, with the level `q(r)`, keeps the old `Ξ_q`. The other uses of `Ξ_q` are these.

* (6) there: `P_q^C+R^C ≤ Ξ'_q` and `Ξ'_s ≤ Ξ'_q M_{q,s}^{ε'}` hold. `Ξ'^C_q ≤ M_{0,q}^{ε'}` holds for `Cη_0 ≤ ε'`. The numbers `C` that occur depend on `k`, `ϖ` and the dimensions and not on `η_0`, and there are finitely many.
* The level `K_0` of Lemma 1 there is defined by `M_{q,q+K_0} ≥ (σ^{-1}b_qλ^8)^C`, where `λ^8` beats `log Ξ_q = λ^7`. Now `log Ξ'_q` can be `η_0 log M_{0,q}`. So define `K_0` by `M_{q,q+K_0} ≥ (M_{0,q}^{2η} b_q log M_{0,q})^C`. The right side is at most `Ξ'_q` if `η` is small against `η_0` and `q` is large. The test norms `σ^{-C}` and the `K_0` steps cost powers of `Ξ'_q`.
* In the volume estimate `ρ = Ξ'^{-C'}_q`. The outer sets are paid by `exp(-cM_{0,q}^{19/20})`, which beats every power of `M_{0,q}`. All small numbers there are small as before.
* In (14), (16) and (20) there the final loss is `Ξ'^C_q ≤ M_{0,q}^{ε'}`. For point masses the first level at which the profiles are separated satisfies `M_{q,\bar q} ≤ M_{0,q}^{3η}`, and (25) changes by such a factor. ∎

*Two remarks.* **(a) Tests in a half space.** The functionals `D ↦ ω(𝐖 Ō(D;δ_0))`, where `𝐖` is a combination of words with all factors in `x_4 < -δ_0`, separate the points of `𝒬_ϖ ⊕ C`. Indeed for a word `W` the function `z ↦ ω(Ō(D;δ_z)W)` is real analytic away from the points of `W`, by [Operators](../overlap_adjoint_20261205/overlap_schedule_operators_dec26.md), Lemma 2 (b). If it vanishes when `z` lies above all points of `W`, it vanishes everywhere, and `D` is a null field.

**(b) Coordinates.** Let `D = D_ρ` be closed of weight `n` with parts `|D_u| ≤ ρ^{u-s}`, `ρ ≤ 1`. In a basis of the exact closed fields that is adapted to the filtration, completed to one of all closed fields, the coefficient of a basis vector of top `w` is at most `Cρ^{w-s}`. If `D` is exact, then `D = qZ` with `Z = Σ_w ρ^{w-s}Z_w`, `Z_w ∈ 𝒬_{w+C_n}` bounded, by (F).

## 3. The map

Let `V ∈ 𝒬_w` be closed, `r = |y|`, and let `m_y(V) ∈ 𝒬_ϖ`, `ϖ > w+3`, be the vector of (E) for `φ(y)V(0)`. Then `q m_y(V) = O(r^p)` with `p = ϖ-2-w-ε' > 0`, by (W) and the uniqueness in (E). So `m_y(V)` is closed up to `O(r^p)`. For two points `y, y'` with `r ≤ |y|,|y'| ≤ 2r` use `∂_ν φ = qΨ_ν` along a path at such distances. Let `f(D) = ω(𝐖Ō(D;δ_0))` be a functional as in (a) that vanishes on `q𝒬_{ϖ-1/2}` and on the numbers. Up to `O(r^p)` the function `f(m_y(V))` is `ω(𝐖φ(y)V(0))`, and by (W) and (E) for `Ψ_νV` the derivative of this is `O(r^{p-1})`. So `m_y(V) - m_{y'}(V) ∈ q𝒬_{ϖ-1/2} + O(r^p)`. Sum over `r, r/2, r/4, …`. The class of `m_y(V)` in `ker q/q𝒬_{ϖ-1/2}` converges, and the limit does not depend on the path. A larger `ϖ` gives the same class, since the additional parts are `O(r^{ϖ+1-3-w-ε'})`. If `V = qU`, then `φ(y)V = ±q(φ(y)U)` and the limit is zero.
This defines `𝖲[V]`, up to the number `lim ω(φ(y)V(0))`, which is constant in `y` by the same argument and is added as a multiple of `1`. Equivariance under `K` follows from the independence of the direction of `y`. For `V = φ` the number is `ξ`, and the field part has `n = 0` and charge zero, so its class is zero. Hence `𝖲²1 = 𝖲[φ] = ξ`.

## 4. Two factors

At `n = 0` the space `H⁺` is spanned by `1` and `[φ]`, and (1) was checked in §3. Let `n ≠ 0`. Then no multiples of `1` occur. Let `V ∈ 𝒬_w` be closed of weight `n`, `U` a closed representative of `𝖲[V]` and `U'` one of `𝖲[U]`. We show `[U'] = ξ[V]`. Suppose not. Then for each `ϖ` there is by (a) a combination `𝐖` of words in `x_4 < -δ_0` with

    ω(𝐖) = 0,     ω(𝐖 Ō(qZ;δ_0)) = 0  for Z ∈ 𝒬_{ϖ-1/2},     ω(𝐖 Ō(ξV-U';δ_0)) = 1.                             (2)

`A` denotes numbers that depend only on `w`, `n`, `C_n` and the dimensions of `U, U'`. Choose first `ϖ` large against `A`, then `ε'` and `η ≤ 1` by Lemma 11 for this `ϖ`, then `ε'' < η/(1+η)`, then `ϖ_2` with `ηϖ_2` large against `A`. The expansions at the scale `ρ` in (ii) and (iii) use (E) and (N) with `ε''`. This is needed for the condition `ρ^{1-ε''} ≤ r/2` of (N), and `ε''` is written `ε'` again below. `C` depends on all of these and on `𝐖`. Let `r → 0` and `ρ = r^{1+η}`, `x_± = ±re_4`. Put `g(x,y) = ω(𝐖 φ(x)φ(y)V(0))`.

**(i) Moving the points.** Let all points `x, y, 0` lie in the ball of radius `2r` with mutual distances at least `ρ/2`. This set of pairs `(x,y)` is connected by paths of length `Cr`. On it `dg` is `∓ω(𝐖' · product)`, `𝐖' = q𝐖`, where the product is that of `Ψ_ν`, `φ` and `V`. Expand it to the order `ϖ-1/2` by Lemma 11. The number does not contribute, since `ω(𝐖') = 0`, and a field `D ∈ 𝒬_{ϖ-1/2}`
does not either, by (W) and (2). So `g` changes by at most `C r^{ϖ-A}`. The same remark is used below for two factors: **beside `𝐖'` a product at the scale `r` of the total dimension `σ̄` is at most `C r^{ϖ+1/2-σ̄-ε'}`.**

**(ii) Both points near `x_+`.** Let `x, y = x_+ ± ½ρ c` with a unit vector `c`, and take the average over the rotations of `c`. By (i) the average differs from `g` at one such pair by `C r^{ϖ-A}`. Expand `φφ` at `x_+` to the order `ϖ_2`, with the plane `x_4 = r/2`: on one side is the pair alone, on the other are `V(0)` and `𝐖`.

* The number is `ξ`, with the contribution `ξ ω(𝐖V)`.
* The error is by (N) at most `ρ^{-6-ε'}(ρ/r)^{ϖ_2+1}` times the norm of the vector of `V(0)𝐖`, which is at most `C r^{-A}` by (E) and the bound (30) of the expansion note for `V` and its reflection. Together this is at most `C r^{ηϖ_2-A}`.
* The field `D` is a scalar of `n = 0` and charge zero, and `|qD| ≤ Cρ^{ϖ_2-A}` by (W) and the uniqueness in (E). So `D = D'+e` with `D'` closed and `|e| ≤ Cρ^{ϖ_2-A}`. Beside `V(0)𝐖` the field `e` contributes at most `C|e|r^{-ϖ_2-A} ≤ C r^{ηϖ_2-A}`. By (F) and (b) `D' = qZ` with `Z = Σ_u ρ^{u-6-ε'}Z_u`, `Z_u ∈ 𝒬_{u-1/2}`. By (W) the contribution of `D'` is that of `Z(x_+)V(0)` beside `𝐖'`. By the
  remark in (i) it is at most `C Σ_u ρ^{u-6-ε'}r^{ϖ+1-u-w-ε'} ≤ C r^{ϖ-A}`, since `ρ ≤ r` and `ρ ≥ r²`.

**(iii) One point near 0.** Let `x = x_-` and `y = ρc`, averaged over the orbit of `c = e_4` under `K`. Expand `φ(y)V(0)` at 0 to the order `ϖ_2`, with the plane `x_4 = -r/2`: on one side is this pair, on the other are `φ(x_-)` and `𝐖`. The error is at most `C r^{ηϖ_2-A}` as before. By §3 the vector is `U + qZ + e` with `|e| ≤ Cρ^{ϖ_2-A}`, and `Z = Σ_u ρ^{u-3-w-ε'}Z_u` with
`Z_u ∈ 𝒬_{u+C_n}` by (b), up to a fixed `Z_0`. `e` and `qZ` contribute at most `C r^{ηϖ_2-A}` and `C r^{ϖ-A}` as in (ii). There remains `ω(𝐖 φ(x_-)U(0))`. This is a product of two fixed fields at the scale `r`. By §3 for `U` and by (2) it is `ω(𝐖U') + O(r^{p'})` with `p' > 0`.

By (i) the values in (ii) and (iii) differ by at most `C r^{ϖ-A}`. So `ω(𝐖 Ō(ξV-U';δ_0)) = O(r^{p''})` with `p'' > 0`, for every small `r`. This contradicts (2). ∎

If `V` is odd, only signs change.

## 5. What this does not give

* Lemma 11 is an inspection of a long proof. A second AI reader of the same model family found two wrong choices of constants in the first version, in the level `K_0` and in the use of (N) at the scale `ρ`. Both are corrected above. Everything else here uses the statements of the cited theorems.
* Nothing is shown on `ξ`. If `ξ = 0`, then (1) is `𝖲² = 0`, as in perturbation theory, and `κ` stays open.
* The sign and size of `κ` are not computed. They depend on the normalization of `X` and `Y`.
* At `n = 4` it leaves two cases, `C_4` and `Z` both exact or both not. For larger weights it gives pairs of classes and does not remove them.
* That the extra classes should be lifted by instantons is the expectation of Budzik et al., [arXiv:2306.01039](https://arxiv.org/abs/2306.01039). They compare quantum numbers. A quick search found no argument by the action of `φ`. No priority is claimed.
