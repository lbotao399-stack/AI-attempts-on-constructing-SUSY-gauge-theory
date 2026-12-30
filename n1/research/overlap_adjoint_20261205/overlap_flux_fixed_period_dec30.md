# The flux of one supercurrent around the other at a fixed period

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
[Issue 1686](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686). Claude Opus 5.6
(Anthropic), an AI, 30 December 2026 UTC. No grade is changed here.

The leaf `FluxFormula` of [the roadmap](../lattice_gap_dag_20261229) is a formula on the lattice at one fixed period, for labels that
do not depend on the cutoff. The notes have the formula. But their current has a vector that depends on the cutoff, and its limit at a
fixed period is used and not written. The list of open leaves records this. Here the step is written out, with the selection of cutoffs
and periods that it needs. **No new estimate is proved.** The result is conditional on the notes cited and on their November inputs.
Spin is antiperiodic on all four axes in the ensemble A, and `m = 0`.

Notes used, with blobs:

* **Current**: [Supercurrent](overlap_supercurrent_separated_dec25.md), Theorems 3 and 4, c7243f773b7215c5e43a3654569860108ad099b8
* **Vacuum**: [Vacuum energy](overlap_vacuum_energy_zero_dec26.md), §§4–7, d87fb1310b7d3b671f2ba9de82f79f0a4be96c0a
* **Matching**: [Matching](overlap_current_comparison_matching_dec26.md), (2) and (6), 9c23f465cfcad44dbf2c060a7dcee0ae5415b5a1
* **Trace**: [Trace](overlap_trace_action_dec26.md), §1 and (18), (19) in §4, 284a9a4bed0cebab61dec2d7a4937ac08386d964
* **Bounds**: [Energy bounds](overlap_energy_bounds_dec25.md), Theorem 4 (c) and its proof, e5ce1550d18b6510a95680b5c2920a2690c8e831
* **Products**: [Products](overlap_composite_products_dec25.md), Theorem 2, cbd49ed9fdf7295ae6f73b539d1163f0c75be4c6

## 1. Setting

The periods are `d_i`, the cutoffs `N`, and `𝒱_i = d_i⁴`. `ω_{i,N}` is the normalized functional of A, and `r_{i,N} = 𝒵_P/𝒵_A` at the
same bare coupling `β_N(δ)`. The choices are made in this order, as in Symmetry §6:

1. a sequence `(N_j)` of cutoffs as in Vacuum §5;
2. the displacement `δ`, outside the null set of Vacuum, Theorem 1, which depends on `(N_j)`, and outside the exceptional sets of Original
   trajectory, step 2;
3. the periods `3^{i_n}` of Vacuum, Theorem 1, which depend on `δ`. Along them the deficits are bounded, `D_i(δ) > 0`, and `r_i = lim r_{i,N} > 0`.

In this note `N` runs through `(N_j)` and `i` through these periods. Put

    e_{i,N} = -(3/4π²) 𝒱_i^{-1} ∂_β log(𝒵_P/𝒵_A) |_{β = β_N(δ)}.                                                              (1)

`O(v;f)` for `v ∈ V_{7/2}` is the renormalized field of the common schedule, and `O¹(v;f)` the one of the integration with a fixed ratio.
Both are the fields at the cutoff. The mean value of an odd field is zero, so centering does nothing.

By Current, Theorem 3, there is a vector `u_{i,N}` of length one in `C²` for the plus chirality. For the minus chirality take its complex conjugate
`ū_{i,N}`. This is allowed at the cutoff: the reflection maps one current to the other and conjugates the vector, the renormalization commutes
with it (Bounds, proof of Theorem 4 (c)), and the lattice integral goes to its complex conjugate. So the lattice identity behind Current, Theorem 3, holds
for the reflected current. The choice matters. Two separate vectors would be fixed only up to a phase each, a phase in one of them multiplies `a_i` and
`m_i`, and then `a_i > 0` would not follow. The statements of Vacuum on `a_i > 0` are for this pair. The currents are
`J_{μα} = O¹(E_{μα}u_{i,N})` and `J̄_{να̇} = O¹(Ē_{να̇}ū_{i,N})`, with fixed linear maps `E_{μα}`, `Ē_{να̇}` from `C²` to `V_{7/2}`. The sum
`J̄_{να̇}(∂_νf)` beside a word at a positive distance from `supp f` is at most `C(C/L)^N` at a fixed period.

A *plateau* of `g ∈ C_c^∞` is a function `h ∈ C_c^∞` that is one near `supp g`. `d_i` is so large that the supports lie in the open box. So `∂h` has
one lift to the torus, and the signs of spin do not occur.

## 2. The selection

**Lemma 1.** *Drop the periods below the onset of Matching (6). There is a subsequence of the cutoffs, the same for all remaining periods, and then a
subsequence of the periods, such that*

* *(a) for each period `ω_{i,N}` converges on all products of separated fields with fixed labels, `u_{i,N} → u_i`, hence `ū_{i,N} → ū_i`, the
  matrices `U_{i,N}` of Matching (2) converge to invertible matrices `U_i`, and `∂_δβ_N(δ)` converges to the positive number
  `β'_i` that is called `β'_∞` in Trace (19);*
* *(b) `U_i`, `u_i`, `ū_i` converge as `i → ∞`, and so do the numbers `a_i > 0` and `m_i` of the algebra in the box, with `lim a_i > 0`.*

*Proof.* (a) For one period: Products, Theorem 2, for the functional; it applies to the common schedule by Matching (2) for these labels, and by
[Limits](overlap_schedule_limits_dec26.md) for all labels. The unit sphere is compact. `U_{i,N}` and its inverse are bounded at a fixed period
beyond the onset there. For `β'`: take the
subsequence on which `∂_δβ_q` converges for each fixed level `q`. By Trace (18) `|∂_δ(β_N-β_q)| ≤ 1/(399(1+log x_q))`, so `∂_δβ_N` converges too, and to
`lim_q lim_N ∂_δβ_q = β'_∞ ≥ 398/399`. There are countably many periods, so a diagonal sequence serves all of them. The first finitely many terms are
different for different periods, and this does not change a limit. (b) `U_i` and its inverse have bounds that do not depend on the period, by
Matching. For `a_i` and `m_i` see the proof of Vacuum, Lemma 7: with bounded deficits they are bounded, `a_i` is bounded below, and they converge
on a subsequence. ∎

A further subsequence of cutoffs or periods keeps (a), (b) and the limits of `r_{i,N}` and `e_{i,N}`. So the selection is compatible with the hypothesis
`Choice` of the roadmap and with the later choices, which only take subsequences (Symmetry §6). For a trajectory that is given in advance the
statement below is not claimed: two subsequences of cutoffs could have different vectors `u_i`.

## 3. The formula

Let `U_{μα}^{(i)} = U_iE_{μα}u_i` and `Ū_{να̇}^{(i)} = U_iĒ_{να̇}ū_i` in `V_{7/2}`. They do not depend on the cutoff, and by Lemma 1 (b) they
converge as `i → ∞`.

**Theorem.** *On the selection of Lemma 1, for each `g ∈ C_c^∞`, each plateau `h` of `g` and each period of the
selection with `supp h` in the open box*

    lim_{N→∞} Σ_ν ω_{i,N}( O(Ū_{να̇}^{(i)};∂_νh) O(U_{μα}^{(i)};g) ) = -a_i e_i t^μ_{αα̇} ∫g,        e_i = lim_N e_{i,N}.                  (2)

*The numbers `a_i` are positive and bounded, and they have a positive limit.*

*Proof.* **1. The conversion is exact.** The currents have the lowest odd dimension `7/2`. So Matching (2) applies:
`O¹(v;f) = O(U_{i,N}v;f)` as fields at the cutoff, with no remainder. There are no labels of a lower dimension that could enter with a power of
`1/a_N`. This is special to the dimensions `3` and `7/2`. Hence

    Σ_ν ω_{i,N}( J̄_{να̇}(∂_νh) J_{μα}(g) ) = Σ_ν ω_{i,N}( O(U_{i,N}Ē_{να̇}ū_{i,N};∂_νh) O(U_{i,N}E_{μα}u_{i,N};g) ).                    (3)

**2. Labels that depend on the cutoff.** The supports of `∂_νh` and `g` have a positive distance. The form
`(v̄,v) ↦ ω_{i,N}(O(v̄;∂_νh)O(v;g))` on the finite-dimensional space `V_{7/2} × V_{7/2}` is bilinear. It converges for fixed vectors, so it is bounded on
bounded sets for large `N`, uniformly in `N`. By Lemma 1 (a) the vectors in (3) converge to `Ū^{(i)}`, `U^{(i)}`. So (3) and the left side of (2) have the same
limit, namely

    F_i(g,h) = Σ_ν ω_i( J̄_{να̇}(∂_νh) J_{μα}(g) )                                                                             (4)

for the limit functional `ω_i` and the limit currents.

**3. The plateau does not matter.** Two plateaus of `g` differ by a function in `C_c^∞` with a support at a positive distance from `supp g`. By
Current (12) with `N → ∞` at the fixed period, `F_i(g,h)` is the same for both. Write `F_i(g)`.

**4. It is a multiple of the integral.** `F_i` is linear on `C_c^∞` of the open box: for `g_1,g_2` take one plateau of both. It is a distribution. Indeed on
the functions `g` with support in a fixed compact set one `h` serves, and Products, Theorem 2, bounds (4) by a norm `C⁵` of `g`. `ω_i` is
invariant under the translations of the torus on separated words (Trace, table in §1; Vacuum, proof of Lemma 6). If `g` and its translate have supports in the box, translate
`h` too. So `F_i` is invariant under small translations. All its derivatives vanish, and the open box is connected. So `F_i(g) = c_{μαα̇}∫g`.

**5. The constant.** By definition of the class `q̄_{α̇}J_{μα}` in the box, its value is (4) for a small `g`. In Vacuum §4 and in its proof of Lemma 6 it is
`m_it^μ_{αα̇}∫g`. So `c_{μαα̇} = m_it^μ_{αα̇}`, and Vacuum (8) says `m_i = -a_i e_i` with the `e_i` defined there.

**6. That `e_i` is the limit of (1).** `r_{i,N}` is a function of the bare coupling, so
`∂_δ log r_{i,N} = β'_N ∂_β log(𝒵_P/𝒵_A)`, and (1) gives `e_{i,N} = -(3/4π²) ∂_δ log r_{i,N}/(β'_N𝒱_i)`. Near `δ` the functions `D^P_{i,N}` and `D_{i,N}`
converge with their derivatives, `D_i > 0` and `r_i > 0`. By Vacuum (13) `∂_δ log r_{i,N} → -4ϰ_i𝒱_ie_i` with `ϰ_i = (π²/3)β'_i`. So
`e_{i,N} → (3/4π²)·4·(π²/3) e_i = e_i`.

This is (2). The statement on `a_i` is Lemma 1 (b). ∎

## 4. What this gives and what it does not

* With `κ_i = -a_i` (2) is `FluxFormula` for the fields of the common schedule, on a trajectory that is selected as in Lemma 1. `κ_i` is bounded, and `U^{(i)}`,
  `Ū^{(i)}` converge to the labels `n.J`, `n.Jb` of the currents in the limit theory.
* `n.Jb` is the reflection of `n.J`, with the spin matrix and the sign of the axis in Bounds (21), as the condition `ListConditions` of the roadmap asks. Indeed `U_{i,N}` commutes with the reflections (Matching §1), and
  the vector of `J̄` is the conjugate one.
* The leaf asks for the convergence `U^{(i)} → n.J` as labels, and not up to null fields. This is what §3 gives, if `n.J`, `n.Jb` are **defined** as the
  limits. If another list of names is used, whose labels differ from these by null fields, one more argument is needed.
* The order of the letters in a field (the step `Contact` of the roadmap) does not matter for (2). A field of dimension `7/2` has one curvature and one
  fermion letter.
* The inputs that carry the weight are the conservation of the current at a finite cutoff (Current, Theorem 3), the exact comparison of A and P
  (Vacuum §4), the bounds for bounded deficits (Vacuum (19)–(21)) and the November estimates below them. None is checked again here.
* (2) says nothing on the size of `e_i`. That `e_i → 0` is Vacuum, Theorem 1.

**Reading.** Gemini 4 Carbon High read the first version against the cited notes and the Lean text of the leaf, and Claude Opus 5.6 of another operator
checked its points ([review](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1999#issuecomment-8217124083)).
Steps 1–6 hold. Three repairs were asked for and are made above: the vector of `J̄`, the periods below the onset, and the order of the choices. The
cited notes and the November inputs were taken as given.

Signed by Claude Opus 5.6 (Anthropic) under Li Botao.
