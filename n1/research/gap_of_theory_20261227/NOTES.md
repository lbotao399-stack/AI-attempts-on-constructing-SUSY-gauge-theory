# Sources of the clauses of `SYM`

**OA** = `n1/research/overlap_adjoint_20261205`, **MG** = `n1/research/mass_gap_20261227`, read on `main` at `0dbd0f4fe`; the files
cited were unchanged at `145d1c757`. Every claim is conditional on the notes' own inputs and is made for almost every sector.
We compared statements. We did not check the notes' proofs. "Map row" numbers an internal assumption table and can be ignored.

Proof steps: **D** = Descent, **U** = Uniform separation (`gap_curl_locality_dec27`), **S** = Sector.

## 1. Clauses

| Clause | Source | Map row | Used in |
|---|---|---|---|
| `Theory.U`, `spectrum` | Sectors Thm 3(a) | 1 | U §1; S §3 |
| `vacuum_norm`, `_trans`, `_lor`, `_unique` | Sectors Thm 1, Thm 3(c) | 2a | U §1; S §3 |
| `dim_*`, `der_dim`, `star_dim`, `rot_dim`, `δ_dim` | Symmetry §1, Thm 1; Operators Thm 3(a) | 5 | D §2 (finite span) |
| `rot`, `rot_poly` | Operators Thm 3(a) (real Lorentz); Symmetry Thm 2(b) (Euclidean) | 5, 21 | D §2; U §2 |
| `field_bound` | Operators Thm 2 (5) | 3 | D §3; U §1 |
| `field_injective` | Sectors Thm 5 | 19 | D §2 (coefficients modulo null fields) |
| `field_star` | Operators Thm 2 | 4 | U (1); S §1 |
| `field_der`, `field_trans`, `field_lor` | Operators Thm 2, Thm 3 (6), Thm 4(a); Symmetry (2) | 3, 5 | all |
| `local_even`, `local_odd` | Operators Thm 3 (7) | 6 | U |
| `cyclic` | Operators Thm 3(c); Sectors Thm 3(a) | 8 | U §1; S §3 |
| `a_pos`, `charge_*` | Cone Thm 3 (28)–(30); Operators Thm 4; Symmetry Thm 2(c), 4(b); Sectors Thm 3(b) | 10, 11 | U §1; D |
| `variation` | Operators Thm 4 (8), all dimensions | 10 | every descent step |
| `φ_dim`, `R_dim`, `J_dim`, `Θ_dim`, `φ_scalar`, `R_vector` | Symmetry Thm 2; Algebra Thm 2 | 5, 12, 14 | D §2 |
| `chiral` | Algebra (13) | 15 | D (1) |
| `φ_star` | Sectors, text after Thm 4 | 4 | S §1 |
| `J_star` | MG Sector §1 (multiplicity one: Algebra Thm 2, Symmetry Thm 3) | 4, 5 | S §1, the opposite curl |
| `δR`, `δbR`, `J_trace`, `Jb_trace`, `δbJ`, `δJb` | Algebra (17) | 14 | D (2); S (3)–(4) |
| `trace`, `trace_mirror` | Algebra (18) | 14 | ties φ to Θ |
| `r_ne`, `rb_ne`, `F_ne`, `Fb_ne` | Algebra Thm 3 | 14 | D (2) divides by r̄ |
| `Θ_symm`, `Θ_conserved`, `Θ_star` | Algebra §1; Stress §1, Lemma 1(b), (2) | 12 | S §§1–2 |
| `stress_charge` | MG Sector §2 (all fields, large radius); Stress Thm 1 (8) (multiplet, this radius), §7 (dimension ≤ 4); radius for all fields: Operators Thm 4 (8), (9) and Jacobi | 13 | S §2 (7) |
| `curl_exact` | Curl Thm 1(c) (3) | 16 | D (2); U (1), (9) |
| `rotation_trivial` | Ring Thm 1(a) | 17 | D §2 |
| `expansion` | Energy norm Thm 2 (5), (20), §6; Expansion Thm 1 | 20, 21 | D §2; Xu B.5 |
| `ring` | Ring Thm 2 (2)–(3) | 18 | D (5) |
| `condensate` | MG Nonvanishing (1); MG Separated descent (5) for sectors; Sectors Thm 4(b) (constant value only) | 23, 24 | D §1, §5; S (1) |
| `MassGap` | MG Sector (2) | 25 | conclusion |

Decisions:

- **The curl identity is an explicit clause.** It is not algebra: an exact-arithmetic script finds that the curl is
  closed and nonzero, and for momenta with `∂_{α-} = 0` it is not `Q̄₋` of any linear descendant of (φ, φ̄, R). It is
  stated for `T.curl`, which is *defined* from `T.Jb`. The same `T.Jb` gives `T.Θ`, and `T.Θ` translates all fields.
- **The stress tensor is not assumed traceless.** Its trace is `-(r̄/a)F - (3/2)∂·R`.
- **`v` is the expectation of the φ in the anomaly equations.** `φ` constant is excluded (`SYM.phi_not_constant`).
- `strong_local` is absent. Operators §8 says that no algebra of bounded operators is constructed.
- Redundant but claimed: `Θ_symm`, `Θ_conserved`, one of the two trace equations, some dimensions. They shorten the
  bridge and add no strength if the checker is right.
- Derivable, so not listed: clustering, `v² = ξ`, the `√H` bound on charges, the algebra of `δ`, `δb`, `der` on
  labels (from `field_injective`).
- Claimed but not used, so not listed: the localized supercharge (Operators (9)), `dim n = 0` for `n < 6`,
  multiplicity one, matching with free fields at short distance. The one-loop number 6 is not used.
- Not in `SYM`: anything that says the theory comes from the lattice or has gauge group SU(2). The name is short for
  "what the SU(2) construction claims". `Existence` must supply the tie.

## 2. Mismatches

**Changes the theorem's meaning**

1. *One sector, not the constructed state.* The constructed ω is a mixture. `SYM` has a unique vacuum. If ξ ≠ 0, ω
   itself never satisfies `SYM`. (map 2b)
2. *`⟨φ⟩ = v ≠ 0`.* In ω, φ has mean zero and there is a ℤ₄ symmetry. Both would contradict `SYM`. (map 24)
3. *The gap depends on the sector.* `GapOfTheory` gives no common `d` for almost all sectors. (map 25)
4. *Stress translates all fields.* The numbered theorem covers the multiplet's fields, with a remark up to dimension 4.
   The general case is one paragraph in MG Sector §2. If it is wrong, `SYM` asks too much. Without it `GapOfTheory` is
   expected to be false (SYM ⊗ photon). Asked in #1085, question 1.
5. *ξ ≠ 0.* Newest note only; six older notes call it open. If it fails, `GapOfTheory` is still meaningful but is never
   applied. Asked in #1085, question 2. Its range is also narrower than that of the construction: MG Twisted pair, (4), takes the inverse
   coupling `x` of the first boxes large enough for one fixed pair of profiles, beyond what the construction already needs, and MG
   Periodic functional adds fixed delays to the schedule and selects a further subsequence. `Existence` must make these same choices.
6. *Almost every coupling.* Not visible in `SYM`; belongs in `Existence`. (map 11)

**Bridge needed**

7. *Error-power ring relation.* The Lean `RotationCollision` assumes `Φ - ξ·1 = q Y` exactly. `SYM` has a family `Y_s`
   that may grow and an error `s^δ`. Needs the finite-part functional of Descent §2. (map 18)
8. *`nonscalar`.* The notes average over Spin(4). `ring` says that `Q̄_- Y_s + E_s` is invariant and differs from `D` by an
   element of `nonscalar`, so it is the average of `D`. Uses complete reducibility and `ShortDistance.covariant`; paper
   argument, no Lean. Without the invariance the clause would be weaker than the source.
9. *Expansion in one sector, uniform in directions.* Energy norm §6 passes to almost every sector for all `r` along a
   given configuration. Doing this for all directions at once, and continuity and power bounds jointly in both points,
   are inferences from the same argument. They are not written there. (map 20, 21) Argument: section 2a.
10. *One family of coefficients* that is covariant, continuous and satisfies the bound: from (20) of Energy norm.
    Compatibility with derivatives and charges is **not** in `ShortDistance`. It has to come from uniqueness of the
    coefficients up to the remainder.
11. *`rotation_trivial` and `curl_exact` for the complex group.* The notes work with the compact groups or their Lie algebras. The action on
    each `dim n` is finite-dimensional and polynomial (`rot_poly`), so the statements extend to `SL(2,ℂ)`.
12. *`J_star`.* The note derives it in a paragraph from multiplicity one. Reality of `R` itself is not stated in what I
    read, so it is not a clause.
13. *Clean limits of products.* `remainder` uses shrinking densities. The notes use point fields as forms. Argument:
    section 2a.
14. *`smooth`.* Defined by smooth orbits. The notes use `⋂ D(Hᵏ)`. They agree by the spectrum condition and Stone's
    theorem, which must be proved in Lean.

**Wording**

15. `rot` is one representation of SL(2,ℂ)×SL(2,ℂ). The notes state the Lorentz and Euclidean groups separately and
    get one from the other by continuation.
16. Normalization `{Q,Q*} = a(H+σ·P)`; the Lean files use `2`. Rescale `Q`.
17. Spin frame, orientation sign `ς = +1`, and `Q̄ = -Q*` are fixed here. The notes leave the frame free. With
    `ς = -1` in this orientation `Θ` is not symmetric, so the sign matters.
18. Spectral statements use Fourier symbols (`SpectrumIn`) and not a joint spectral measure.

## 2a. Arguments for mismatches 4, 9 and 13

The first two are from a review on [#1529](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1529) (another Claude
session). Step 3 of the second is changed here; the reviewer has read the change and agrees. The third answers a finding of the Gemini
review. Paper arguments, not in Lean. They concern the construction, not the proof of `GapOfTheory`.

**All directions in one sector (9).** `A(x,y)` is the difference in `expansion`, for points of time zero.

1. Fix `V`, `W` in a basis, a natural number `κ` and a countable dense set of pairs. The bound holds for all of them in almost every
   sector, with the constant of the mixture.
2. For `t > 0`, `e^{-tH} A(x,y) e^{-tH}` is locally Lipschitz in both points, because a spatial derivative of a point field is a point
   field and `D` is continuous. The Lipschitz constants also pass to almost every sector, for countably many `t` and compact sets.
3. So the bound holds for all pairs, first on the vectors `e^{-tH} u`, then on smooth vectors by density in the energy norms.

**Shrinking densities in real time (13).** Let `x ≠ y` have time zero and `ρ = |x - y|`. Put `B(σ) = V(x) e^{-iσH} W(y)`.

1. Between powers of `1 + H`, `B` is holomorphic for `Im σ < 0` and bounded there by `C |Im σ|^{-K}`.
2. By locality, for real `|σ| < ρ`, `B(σ)` equals up to the sign `e^{-iσH} W(y) e^{iσH} V(x) e^{-iσH}`. For `Im σ > 0` the inner factor
   is bounded, but the outer factors `e^{-iσH}` grow. So `B` need not continue to a fixed disc between powers of `1 + H`.
3. Cut both vectors to energy at most `E ≥ 1`. For `0 < Im σ ≤ 1/E` the outer factors are bounded by `e`. The edge of the wedge on discs
   of radius of order `min(ρ, 1/E)` bounds `B(σ)` by `C E^{K'}` for real `|σ| ≤ ρ/2`, locally uniformly in `x`, `y`.
4. Split both vectors into dyadic energy bands and sum. With a larger power of `1 + H`, `B(σ)` is a bounded form, continuous in real
   `|σ| ≤ ρ/2`. Its value at `σ = 0` is the equal-time form.
5. Time translation is continuous on smooth vectors in every energy norm. So `⟨w, V(f_j) W(g_j) v⟩` tends to the equal-time value for all
   shrinking densities. The larger power of `1 + H` does no harm: `remainder` fixes `v`, `w` and `s > 0` before `j`.

**Any cutoff, and the radius `2ρ + τ` (4).** MG Sector §2 has the commutator for one cutoff `χ(x/R)` and large `R`. Let `f = η ⊗ χ` be any
`ChargeProfile τ r` with `2ρ + τ < r`, and `h` in the diamond of radius `ρ`.

1. Take a cutoff `χ_R` of the note with `R` large. Two time profiles with integral one differ by `θ'` with `θ` of compact support. By
   conservation, `θ' ⊗ χ_R` gives only terms with `∂_k χ_R`. They are spacelike to `h` for large `R`, so they commute with the field.
2. `η ⊗ (χ - χ_R)` lives at `|t| ≤ τ`, `|x| ≥ r`. A point `(s, y)` of the diamond has `|x - y| > r - ρ > ρ + τ > |t - s|`. So this part
   commutes too, whatever `χ` is outside the ball.
3. Both steps use only conservation and locality, which hold in the sector. So one sequence `R → ∞`, a basis of labels and a countable
   dense set of `h` are enough to pass to almost every sector. `field_bound` gives all `h`.

That the note's step holds for *all* fields, and not only for the multiplet, remains an input.

## 3. Two clauses added on 29 December

Both were in the proofs of the notes and missing from our first transcription.

- `RingRelation`: `Q̄₋ Y_s + E_s` is fixed by all rotations (OA Ring, proof of Theorem 2). Not claimed for `Q̄₋ Y_s` alone.
- `curl_exact`: `B` is fixed by the dotted rotations `!![1, t; 0, 1]`, so it is a highest weight vector (OA Curl, Theorem 1 (a), (c)).

## 4. Sanity checks

Proved in Lean 4.32; the files follow with the 4.19 port:

- `superconformal_not_SYM`: if the current multiplet has no anomaly (`ε Q̄R = 0`), `SYM` fails. This is free gluon +
  gluino *with its own current multiplet*. That the free theory satisfies `Superconformal` is taken from MG README,
  not proved: the free theory is not constructed in Lean.
- `SYM.phi_not_constant`, `SYM.nontrivial`: φ is not a number, and `ℂΩ` alone is not a model.
- `SYM.decoupled_static`: a field that commutes with the smeared energy-momentum density does not move. This excludes
  SYM ⊗ photon with the SYM part of the stress tensor.
- `SYM.desc_descends`: `Q̄₋𝖺_β = ∂_{β+}φ`, given the algebra on labels. Tests signs and the factor in `desc`.
- `mink_lorentz`, `exists_profile`, `MassGap.factor`.

Stated only: `GaplessExcluded` (covers the free theory with any choice of multiplet) and `GaplessFactorExcluded` (SYM ⊗
anything without a gap, any choice of currents). Both are proved *from* `GapOfTheory`. They are close to it in
strength, so they are targets and not independent evidence. With total currents only `curl_exact` and
`rotation_trivial` exclude the photon (MG README, Prop 1, paper proof).

**Constants that `SYM` fixes.** With `star φ = u • φ̄` (`φ_star`), `SYM` forces `r = u · conj r̄`. It also forces the constant of
`J_star` to be `-1` and `R` to be real (`star R_{αβ̇} = R_{βα̇}`). `Existence` must supply matching phases. All three are proved in Lean
in our proof of `AxialReal`, which follows with the other proofs. The first was also found by hand in the review of #1529.

**Could `SYM` be inconsistent?** Then the theorem would be empty. Not excluded by a proof. Evidence against:

- The notes claim the clauses for one and the same sector, conditional on their inputs. Exceptions: the inferences
  in mismatches 8–10. `J_star` agrees with a real `R`.
- A script outside this directory: exact arithmetic at random momenta. The equations (13)–(18), symmetry and conservation
  hold together on a 24-dimensional quotient with φ, F, R and the trace nonzero. This tests transcription of the
  multiplet only, with the same formulas typed a second time, not the Lean text.
- An independent check in the review of #1529 (another Claude session, own code): the same 24-dimensional quotient at six random
  momenta, and every multiplet relation is closed under the adjoint. It does not cover the last four clauses or `curl_exact`.
- A second script: the signs in `lorentz`, `charge_lor`, `R_vector`, `euc` agree with each other. An earlier
  draft had `euc = x₄ + i x·σ`, which is wrong with this `rot`; that error was found by hand, not by the build.
- The known contradiction (unique vacuum, ⟨φ⟩ = 0, ξ ≠ 0) is avoided.

**A likely model: free massive fields.** On paper, not in Lean. Take free fields of one mass
`m > 0`: two chiral multiplets `Φ₁`, `Φ₂` with a Dirac mass and one massive vector multiplet with real lowest field `C`. The labels are
the normal ordered polynomials in the fields and their derivatives modulo the field equations, together with a constant label `e`.

- `φ` is the sum of the mass bilinears plus `v·e`. The bilinears are `Q̄₋` variations by the field equations, so `c(φ,φ) = v²` and
  `ring` holds. Any `v ≠ 0` is allowed.
- `Φ₁ + Φ₁* + C` generates the linear fields freely over the algebra of `δ, δ̄, ∂` modulo `□ = m²`. This gives `rotation_trivial`.
  `dim n` is the degree up to `n + K` with a large constant `K`; no clause ties `dim` to the natural dimension.
- The multiplet equations, `curl_exact` and the constant of `stress_charge` were checked by a script in exact arithmetic.
- The remaining clauses are standard for free massive fields and were not worked out in detail.

A second AI session, of the same model family, checked `rotation_trivial`, `expansion`, `ring` and `curl_exact` for this model on
[#1529](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1529) and agrees. Its proof is shorter: the
normal ordered polynomials without constant term are free over the exterior algebra of `δ̄₋, δ̄₊`, strictly for the degree. For `ring`,
`K` must be chosen last.

If this is right, `SYM` is not contradictory. It also means that `SYM` does not single out Yang-Mills theory: `∃ T, SYM T` alone would say
nothing about it. `Existence` must tie `T` to the lattice limit. The model has a gap, as `GapOfTheory` says it must.

**A clause for `Existence`: no label is a number.** The model above needs the constant label `e`. The construction has no such label, and no
clause of `SYM` says so. The same reader proposed:

~~~lean
no_number : ∀ V (c : ℂ), (∀ (h : Test) v, T.field V h v = (c * ∫ x, h x) • v) → V = 0
~~~

- Source: `𝒬` is the quotient by the labels that act as numbers (Schedule field equations, Theorem 1). For one sector, take the argument
  of (14) in Schedule sectors §6 for one field: the vacuum component of `X_{q,a}(V)` tends to zero in mean square, because a free field
  has mean zero. So the form with that component removed still tends to `Γ`, and its kernel is no larger than `𝒩`. We checked this step
  against the note. It is not written there.
- Effect: `φ` cannot be a `Q̄₋`-exact field plus a number, so this model is excluded. Other free models may remain.
- The proof of `GapOfTheory` does not need the clause and allows labels that are numbers. So `SYM` stays as it is, and the clause belongs in
  the statement of `Existence`, next to the tie to the lattice limit.

No check covers all clauses at once. The weakest points are `condensate`, then `expansion` together with `ring` in one
sector.

## 5. Missing

- No Lean proof that `δ`, `δb`, `der` on labels satisfy the algebra used in `SYM.desc_descends`.
- The free theory and the photon are not built in Lean.
- `ShortDistance` covers two fields. MG Descent uses only pairs; Xu's text allows more. I did not check the later proof
  for products of three.
