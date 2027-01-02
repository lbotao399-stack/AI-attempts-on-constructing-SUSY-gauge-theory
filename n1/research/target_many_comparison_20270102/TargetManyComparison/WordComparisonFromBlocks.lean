import TargetReconstruction.Auxiliary.Words
import TargetAuxiliaryPositive.AuxiliaryPositive

/-!
# Row 11 (`TargetReconstruction.RawArray.WordComparison`, `#2589`) from Step 5 error blocks

Closed, non-circular reductions decomposing `RawArray.WordComparison.close` into the explicit
Step 5 error blocks documented in `TargetReconstruction/Statements/ComparedWords.lean`:

1. Literal-to-depth-`t` physical word difference (`≤ ε / 3`, or rate `r₁ t → 0`),
2. Auxiliary flow start/fit & normalized integral difference at fixed depth `t`
   (`≤ ε / 3`, or tending to `0` as `n → ∞` for all large `t`),
3. Plane shift (`-a/2 → 0`), reflected forward plaquette, and `mix`-adjoint commutation error
   (`≤ ε / 3`, or rate `r₃ t → 0`),
4. Explicit `InPast` support-range condition (`∀ i, InPast (W t n (w i))`),
5. Explicit `0 ≤ u t n` nonnegativity.

We also isolate the bounded-deficit physical partition function lower bound via
`normalized_diff_le_of_lower_bound` (`‖N₁ / Z₁ - N₂ / Z₂‖ ≤ (η₁ + η₂ * K) / δ`), and compose
with the already-proved `TargetReconstruction.reflectionFromWords` and
`TargetAuxiliaryPositive.auxiliaryPositive_proved` to obtain reflection positivity of every
cutoff limit.

No physical Step 5 estimate is proved here. No factorization `D(FG) = D(F) D(G)` is assumed.
-/

set_option autoImplicit false

namespace TargetManyComparison

open Filter Paper TargetReconstruction
open scoped Topology ComplexConjugate

variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}

/-! ## 1. Auxiliary algebraic lemmas for Step 5 -/

/-- Exact ratio perturbation bound isolating the bounded-deficit physical partition function
lower bound `0 < δ ≤ ‖Z₁‖`. -/
theorem normalized_diff_le_of_lower_bound {N₁ Z₁ N₂ Z₂ : ℂ} {δ η₁ η₂ K : ℝ}
    (hδ : 0 < δ) (hZ₁ : δ ≤ ‖Z₁‖) (hZ₂ : Z₂ ≠ 0)
    (hN : ‖N₁ - N₂‖ ≤ η₁) (hZ : ‖Z₁ - Z₂‖ ≤ η₂) (hK : ‖N₂ / Z₂‖ ≤ K) :
    ‖N₁ / Z₁ - N₂ / Z₂‖ ≤ (η₁ + η₂ * K) / δ := by
  have hZ₁_ne : Z₁ ≠ 0 := norm_pos_iff.mp (hδ.trans_le hZ₁)
  have hsplit : N₁ / Z₁ - N₂ / Z₂ = (N₁ - N₂) / Z₁ + ((Z₂ - Z₁) / Z₁) * (N₂ / Z₂) := by
    field_simp [hZ₁_ne, hZ₂]
    ring
  rw [hsplit]
  have hη₁ : 0 ≤ η₁ := (norm_nonneg _).trans hN
  have hη₂ : 0 ≤ η₂ := (norm_nonneg _).trans hZ
  have hK_nn : 0 ≤ K := (norm_nonneg _).trans hK
  calc
    ‖(N₁ - N₂) / Z₁ + ((Z₂ - Z₁) / Z₁) * (N₂ / Z₂)‖
        ≤ ‖(N₁ - N₂) / Z₁‖ + ‖((Z₂ - Z₁) / Z₁) * (N₂ / Z₂)‖ := norm_add_le _ _
    _ = ‖N₁ - N₂‖ / ‖Z₁‖ + (‖Z₁ - Z₂‖ / ‖Z₁‖) * ‖N₂ / Z₂‖ := by
          rw [norm_div, norm_mul, norm_div, norm_sub_rev Z₂ Z₁]
    _ ≤ η₁ / δ + (η₂ / δ) * K := by
          refine add_le_add (div_le_div₀ hη₁ hN hδ hZ₁) ?_
          exact mul_le_mul (div_le_div₀ hη₂ hZ hδ hZ₁) hK (norm_nonneg _) (div_nonneg hη₂ hδ.le)
    _ = (η₁ + η₂ * K) / δ := by ring

/-- Sanity lemma for the `ComparedWords.lean` parameter convention `u = 2 * s`, `M = m / (1 - m)`. -/
theorem auxParams_of_centered_mass {s m : ℝ} (hs : 0 ≤ s) (hm : |m| < 1) :
    0 ≤ 2 * s ∧ 1 - m ≠ 0 := by
  refine ⟨by linarith, ?_⟩
  have hlt : m < 1 := (abs_lt.mp hm).2
  linarith

/-! ## 2. Five-block decomposition of `RawArray.WordComparison` -/

/-- The five explicit Step 5 blocks for whole words in the past half, matching
`TargetReconstruction/Statements/ComparedWords.lean`. -/
structure WordComparisonBlocks (X : RawArray p N Z) (c : SU2 → ℝ) (β : ℕ → ℕ → ℝ) (m : ℕ) where
  /-- Auxiliary coupling, heat-flow length, and additive mass. -/
  β' : ℕ → ℕ → ℝ
  u : ℕ → ℕ → ℝ
  M : ℕ → ℕ → ℝ
  /-- Auxiliary whole-word observable (no single-field factorization assumed). -/
  W : ℕ → ∀ n, Word X.R → GaugeField (N m n * 2) → Grassmann (N m n)
  /-- Per-family explicit decomposition into the five blocks. -/
  blocks : ∀ (k : ℕ) (w w' : Fin k → Word X.R),
    (∀ i, Separate (p m) (w i) ∧ InHalf (p m) (w i)) →
    (∀ i, List.Forall₂ (fun e e' => e'.1 = X.θ • e.1 ∧ ∀ x, e'.2 (flip x) = conj (e.2 x))
      (w i) (w' i).reverse) →
    ∃ (P_depth A_shifted : ℕ → ℕ → Fin k → Fin k → ℂ),
      (∀ ε₁ > 0, ∃ t₁, ∀ t ≥ t₁, ∀ᶠ n in atTop, ∀ i j,
        ‖X.value c β m n (w' i ++ w j) - P_depth t n i j‖ ≤ ε₁) ∧
      (∀ ε₂ > 0, ∃ t₂, ∀ t ≥ t₂, ∀ᶠ n in atTop, ∀ i j,
        ‖P_depth t n i j - A_shifted t n i j‖ ≤ ε₂) ∧
      (∀ ε₃ > 0, ∃ t₃, ∀ t ≥ t₃, ∀ᶠ n in atTop,
        ∀ θ : Grassmann (N m n) → Grassmann (N m n), IsMirror θ → ∀ i j,
          ‖A_shifted t n i j -
            auxExpectation (β' t n) c (u t n) (M t n)
              (fun U => θ (W t n (w i) (mirrorLinks U)) * W t n (w j) U)‖ ≤ ε₃) ∧
      (∃ t₄, ∀ t ≥ t₄, ∀ᶠ n in atTop, ∀ i, InPast (W t n (w i))) ∧
      (∃ t₅, ∀ t ≥ t₅, ∀ᶠ n in atTop, 0 ≤ u t n)

/-- **Row 11 (`RawArray.WordComparison`) from the five Step 5 error blocks.** -/
theorem wordComparison_of_blocks {X : RawArray p N Z} {c : SU2 → ℝ} {β : ℕ → ℕ → ℝ} {m : ℕ}
    (B : WordComparisonBlocks X c β m) :
    Nonempty (X.WordComparison c β m) := by
  refine ⟨{
    β' := B.β'
    u := B.u
    M := B.M
    W := B.W
    close := ?_ }⟩
  intro k w w' hw hr ε hε
  obtain ⟨P_depth, A_shifted, h1, h2, h3, h4, h5⟩ := B.blocks k w w' hw hr
  have hε3 : 0 < ε / 3 := by linarith
  obtain ⟨t₁, ht₁⟩ := h1 (ε / 3) hε3
  obtain ⟨t₂, ht₂⟩ := h2 (ε / 3) hε3
  obtain ⟨t₃, ht₃⟩ := h3 (ε / 3) hε3
  obtain ⟨t₄, ht₄⟩ := h4
  obtain ⟨t₅, ht₅⟩ := h5
  let t : ℕ := max (max t₁ t₂) (max t₃ (max t₄ t₅))
  have le₁ : t₁ ≤ t := le_trans (le_max_left _ _) (le_max_left _ _)
  have le₂ : t₂ ≤ t := le_trans (le_max_right _ _) (le_max_left _ _)
  have le₃ : t₃ ≤ t := le_trans (le_max_left _ _) (le_max_right _ _)
  have le₄ : t₄ ≤ t := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have le₅ : t₅ ≤ t := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  refine ⟨t, ?_⟩
  filter_upwards [ht₁ t le₁, ht₂ t le₂, ht₃ t le₃, ht₄ t le₄, ht₅ t le₅] with n e1 e2 e3 e4 e5
  refine ⟨e5, e4, fun θ hθ i j => ?_⟩
  set v0 := X.value c β m n (w' i ++ w j)
  set v1 := P_depth t n i j
  set v2 := A_shifted t n i j
  set v3 := auxExpectation (B.β' t n) c (B.u t n) (B.M t n)
    (fun U => θ (B.W t n (w i) (mirrorLinks U)) * B.W t n (w j) U)
  have htri : ‖v0 - v3‖ ≤ ‖v0 - v1‖ + ‖v1 - v2‖ + ‖v2 - v3‖ := by
    calc
      ‖v0 - v3‖ = ‖(v0 - v1) + (v1 - v2) + (v2 - v3)‖ := by congr 1; ring
      _ ≤ ‖(v0 - v1) + (v1 - v2)‖ + ‖v2 - v3‖ := norm_add_le _ _
      _ ≤ ‖v0 - v1‖ + ‖v1 - v2‖ + ‖v2 - v3‖ := add_le_add (norm_add_le _ _) le_rfl
  linarith [htri, e1 i j, e2 i j, e3 θ hθ i j]

/-! ## 3. Variant with fixed-`t` cutoff convergence (`n → ∞`) and vanishing depth rates -/

/-- Variant of `WordComparisonBlocks` where Block 2 is stated as fixed-depth cutoff convergence
`Tendsto (fun n => P_depth t n i j - A_shifted t n i j) atTop (𝓝 0)` and Blocks 1, 3 are stated
with vanishing depth rates `r₁ t → 0`, `r₃ t → 0`. -/
structure WordComparisonRateBlocks (X : RawArray p N Z) (c : SU2 → ℝ) (β : ℕ → ℕ → ℝ) (m : ℕ) where
  β' : ℕ → ℕ → ℝ
  u : ℕ → ℕ → ℝ
  M : ℕ → ℕ → ℝ
  W : ℕ → ∀ n, Word X.R → GaugeField (N m n * 2) → Grassmann (N m n)
  blocks : ∀ (k : ℕ) (w w' : Fin k → Word X.R),
    (∀ i, Separate (p m) (w i) ∧ InHalf (p m) (w i)) →
    (∀ i, List.Forall₂ (fun e e' => e'.1 = X.θ • e.1 ∧ ∀ x, e'.2 (flip x) = conj (e.2 x))
      (w i) (w' i).reverse) →
    ∃ (P_depth A_shifted : ℕ → ℕ → Fin k → Fin k → ℂ) (r₁ r₃ : ℕ → ℝ),
      Tendsto r₁ atTop (𝓝 0) ∧
      Tendsto r₃ atTop (𝓝 0) ∧
      (∀ᶠ t in atTop, ∀ᶠ n in atTop, ∀ i j,
        ‖X.value c β m n (w' i ++ w j) - P_depth t n i j‖ ≤ r₁ t) ∧
      (∀ᶠ t in atTop, ∀ i j,
        Tendsto (fun n => P_depth t n i j - A_shifted t n i j) atTop (𝓝 0)) ∧
      (∀ᶠ t in atTop, ∀ᶠ n in atTop,
        ∀ θ : Grassmann (N m n) → Grassmann (N m n), IsMirror θ → ∀ i j,
          ‖A_shifted t n i j -
            auxExpectation (β' t n) c (u t n) (M t n)
              (fun U => θ (W t n (w i) (mirrorLinks U)) * W t n (w j) U)‖ ≤ r₃ t) ∧
      (∀ᶠ t in atTop, ∀ᶠ n in atTop, ∀ i, InPast (W t n (w i))) ∧
      (∀ᶠ t in atTop, ∀ᶠ n in atTop, 0 ≤ u t n)

/-- Convert `WordComparisonRateBlocks` directly to `RawArray.WordComparison`. -/
theorem wordComparison_of_rate_blocks {X : RawArray p N Z} {c : SU2 → ℝ} {β : ℕ → ℕ → ℝ} {m : ℕ}
    (B : WordComparisonRateBlocks X c β m) :
    Nonempty (X.WordComparison c β m) := by
  refine ⟨{
    β' := B.β'
    u := B.u
    M := B.M
    W := B.W
    close := ?_ }⟩
  intro k w w' hw hr ε hε
  obtain ⟨P_depth, A_shifted, r₁, r₃, hr₁, hr₃, h1, h2, h3, h4, h5⟩ := B.blocks k w w' hw hr
  have hε3 : 0 < ε / 3 := by linarith
  have hr₁_ev : ∀ᶠ t in atTop, r₁ t < ε / 3 := hr₁.eventually (gt_mem_nhds hε3)
  have hr₃_ev : ∀ᶠ t in atTop, r₃ t < ε / 3 := hr₃.eventually (gt_mem_nhds hε3)
  have hall : ∀ᶠ t in atTop,
      r₁ t < ε / 3 ∧ r₃ t < ε / 3 ∧
      (∀ᶠ n in atTop, ∀ i j, ‖X.value c β m n (w' i ++ w j) - P_depth t n i j‖ ≤ r₁ t) ∧
      (∀ i j, Tendsto (fun n => P_depth t n i j - A_shifted t n i j) atTop (𝓝 0)) ∧
      (∀ᶠ n in atTop, ∀ θ : Grassmann (N m n) → Grassmann (N m n), IsMirror θ → ∀ i j,
        ‖A_shifted t n i j -
          auxExpectation (B.β' t n) c (B.u t n) (B.M t n)
            (fun U => θ (B.W t n (w i) (mirrorLinks U)) * B.W t n (w j) U)‖ ≤ r₃ t) ∧
      (∀ᶠ n in atTop, ∀ i, InPast (B.W t n (w i))) ∧
      (∀ᶠ n in atTop, 0 ≤ B.u t n) := by
    filter_upwards [hr₁_ev, hr₃_ev, h1, h2, h3, h4, h5] with t a1 a2 a3 a4 a5 a6 a7
    exact ⟨a1, a2, a3, a4, a5, a6, a7⟩
  obtain ⟨t, hlt₁, hlt₃, e1t, e2t, e3t, e4t, e5t⟩ := hall.exists
  have e2_ev : ∀ᶠ n in atTop, ∀ i j, ‖P_depth t n i j - A_shifted t n i j‖ ≤ ε / 3 := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    have hlt := (Metric.tendsto_nhds.mp (e2t i j) (ε / 3) hε3)
    exact hlt.mono fun n hn => by
      rw [dist_zero_right] at hn
      exact hn.le
  refine ⟨t, ?_⟩
  filter_upwards [e1t, e2_ev, e3t, e4t, e5t] with n e1 e2 e3 e4 e5
  refine ⟨e5, e4, fun θ hθ i j => ?_⟩
  set v0 := X.value c β m n (w' i ++ w j)
  set v1 := P_depth t n i j
  set v2 := A_shifted t n i j
  set v3 := auxExpectation (B.β' t n) c (B.u t n) (B.M t n)
    (fun U => θ (B.W t n (w i) (mirrorLinks U)) * B.W t n (w j) U)
  have htri : ‖v0 - v3‖ ≤ ‖v0 - v1‖ + ‖v1 - v2‖ + ‖v2 - v3‖ := by
    calc
      ‖v0 - v3‖ = ‖(v0 - v1) + (v1 - v2) + (v2 - v3)‖ := by congr 1; ring
      _ ≤ ‖(v0 - v1) + (v1 - v2)‖ + ‖v2 - v3‖ := norm_add_le _ _
      _ ≤ ‖v0 - v1‖ + ‖v1 - v2‖ + ‖v2 - v3‖ := add_le_add (norm_add_le _ _) le_rfl
  linarith [htri, e1 i j, hlt₁, e2 i j, e3 θ hθ i j, hlt₃]

/-! ## 4. Partition-function-aware variant separating `δ ≤ ‖Z_phys‖` -/

/-- Variant of `WordComparisonBlocks` separating the bounded-deficit physical partition function
lower bound `δ ≤ ‖Z_phys‖` inside the physical-to-auxiliary normalized integral comparison. -/
structure WordComparisonPartitionBlocks (X : RawArray p N Z) (c : SU2 → ℝ) (β : ℕ → ℕ → ℝ) (m : ℕ) where
  β' : ℕ → ℕ → ℝ
  u : ℕ → ℕ → ℝ
  M : ℕ → ℕ → ℝ
  W : ℕ → ∀ n, Word X.R → GaugeField (N m n * 2) → Grassmann (N m n)
  blocks : ∀ (k : ℕ) (w w' : Fin k → Word X.R),
    (∀ i, Separate (p m) (w i) ∧ InHalf (p m) (w i)) →
    (∀ i, List.Forall₂ (fun e e' => e'.1 = X.θ • e.1 ∧ ∀ x, e'.2 (flip x) = conj (e.2 x))
      (w i) (w' i).reverse) →
    ∃ (N_phys N_aux : ℕ → ℕ → Fin k → Fin k → ℂ)
      (Z_phys Z_aux : ℕ → ℕ → ℂ)
      (A_shifted : ℕ → ℕ → Fin k → Fin k → ℂ)
      (δ K : ℝ),
      0 < δ ∧ 0 ≤ K ∧
      (∀ ε₁ > 0, ∃ t₁, ∀ t ≥ t₁, ∀ᶠ n in atTop, ∀ i j,
        ‖X.value c β m n (w' i ++ w j) - N_phys t n i j / Z_phys t n‖ ≤ ε₁) ∧
      (∀ η > 0, ∃ t₂, ∀ t ≥ t₂, ∀ᶠ n in atTop,
        δ ≤ ‖Z_phys t n‖ ∧ Z_aux t n ≠ 0 ∧ ‖Z_phys t n - Z_aux t n‖ ≤ η ∧
        ∀ i j, ‖N_phys t n i j - N_aux t n i j‖ ≤ η ∧
          ‖N_aux t n i j / Z_aux t n‖ ≤ K ∧
          N_aux t n i j / Z_aux t n = A_shifted t n i j) ∧
      (∀ ε₃ > 0, ∃ t₃, ∀ t ≥ t₃, ∀ᶠ n in atTop,
        ∀ θ : Grassmann (N m n) → Grassmann (N m n), IsMirror θ → ∀ i j,
          ‖A_shifted t n i j -
            auxExpectation (β' t n) c (u t n) (M t n)
              (fun U => θ (W t n (w i) (mirrorLinks U)) * W t n (w j) U)‖ ≤ ε₃) ∧
      (∃ t₄, ∀ t ≥ t₄, ∀ᶠ n in atTop, ∀ i, InPast (W t n (w i))) ∧
      (∃ t₅, ∀ t ≥ t₅, ∀ᶠ n in atTop, 0 ≤ u t n)

/-- Convert `WordComparisonPartitionBlocks` to `RawArray.WordComparison` using
`normalized_diff_le_of_lower_bound`. -/
theorem wordComparison_of_partition_blocks {X : RawArray p N Z} {c : SU2 → ℝ} {β : ℕ → ℕ → ℝ} {m : ℕ}
    (B : WordComparisonPartitionBlocks X c β m) :
    Nonempty (X.WordComparison c β m) := by
  refine wordComparison_of_blocks {
    β' := B.β'
    u := B.u
    M := B.M
    W := B.W
    blocks := ?_ }
  intro k w w' hw hr
  obtain ⟨N_phys, N_aux, Z_phys, Z_aux, A_shifted, δ, K, hδ, hK, h1, h2, h3, h4, h5⟩ :=
    B.blocks k w w' hw hr
  refine ⟨fun t n i j => N_phys t n i j / Z_phys t n, A_shifted, h1, ?_, h3, h4, h5⟩
  intro ε₂ hε₂
  let η : ℝ := ε₂ * δ / (1 + K)
  have hη : 0 < η := div_pos (mul_pos hε₂ hδ) (by linarith)
  obtain ⟨t₂, ht₂⟩ := h2 η hη
  refine ⟨t₂, fun t ht => (ht₂ t ht).mono ?_⟩
  rintro n ⟨hZp, hZa, hZd, hrest⟩ i j
  obtain ⟨hNd, hKb, hAeq⟩ := hrest i j
  rw [← hAeq]
  refine (normalized_diff_le_of_lower_bound hδ hZp hZa hNd hZd hKb).trans_eq ?_
  dsimp only [η]
  have h1K : (1 + K) ≠ 0 := by linarith
  field_simp [hδ.ne', h1K]

/-! ## 5. Single-mirror convenience variant (via `exists_mirror` and `IsMirror.unique`) -/

/-- Convenience version of `WordComparisonBlocks` asking for Block 3 only for some mirror map `θ₀`
(automatically transferred to all `IsMirror θ` by `IsMirror.unique`). -/
theorem wordComparison_of_exists_mirror_blocks
    {X : RawArray p N Z} {c : SU2 → ℝ} {β : ℕ → ℕ → ℝ} {m : ℕ}
    (β' u M : ℕ → ℕ → ℝ)
    (W : ℕ → ∀ n, Word X.R → GaugeField (N m n * 2) → Grassmann (N m n))
    (hblocks : ∀ (k : ℕ) (w w' : Fin k → Word X.R),
      (∀ i, Separate (p m) (w i) ∧ InHalf (p m) (w i)) →
      (∀ i, List.Forall₂ (fun e e' => e'.1 = X.θ • e.1 ∧ ∀ x, e'.2 (flip x) = conj (e.2 x))
        (w i) (w' i).reverse) →
      ∃ (P_depth A_shifted : ℕ → ℕ → Fin k → Fin k → ℂ),
        (∀ ε₁ > 0, ∃ t₁, ∀ t ≥ t₁, ∀ᶠ n in atTop, ∀ i j,
          ‖X.value c β m n (w' i ++ w j) - P_depth t n i j‖ ≤ ε₁) ∧
        (∀ ε₂ > 0, ∃ t₂, ∀ t ≥ t₂, ∀ᶠ n in atTop, ∀ i j,
          ‖P_depth t n i j - A_shifted t n i j‖ ≤ ε₂) ∧
        (∀ ε₃ > 0, ∃ t₃, ∀ t ≥ t₃, ∀ᶠ n in atTop,
          ∃ θ₀ : Grassmann (N m n) → Grassmann (N m n), IsMirror θ₀ ∧ ∀ i j,
            ‖A_shifted t n i j -
              auxExpectation (β' t n) c (u t n) (M t n)
                (fun U => θ₀ (W t n (w i) (mirrorLinks U)) * W t n (w j) U)‖ ≤ ε₃) ∧
        (∃ t₄, ∀ t ≥ t₄, ∀ᶠ n in atTop, ∀ i, InPast (W t n (w i))) ∧
        (∃ t₅, ∀ t ≥ t₅, ∀ᶠ n in atTop, 0 ≤ u t n)) :
    Nonempty (X.WordComparison c β m) := by
  refine wordComparison_of_blocks {
    β' := β'
    u := u
    M := M
    W := W
    blocks := ?_ }
  intro k w w' hw hr
  obtain ⟨P_depth, A_shifted, h1, h2, h3, h4, h5⟩ := hblocks k w w' hw hr
  refine ⟨P_depth, A_shifted, h1, h2, ?_, h4, h5⟩
  intro ε₃ hε₃
  obtain ⟨t₃, ht₃⟩ := h3 ε₃ hε₃
  refine ⟨t₃, fun t ht => (ht₃ t ht).mono ?_⟩
  rintro n ⟨θ₀, hθ₀, hb⟩ θ hθ i j
  have hθeq : θ = θ₀ := hθ.unique hθ₀
  rw [hθeq]
  exact hb i j

/-! ## 6. Composition with `TargetReconstruction.reflectionFromWords` and `AuxiliaryPositive` -/

/-- Exact reflection positivity of every cutoff limit at period `p m`, composing
`wordComparison_of_blocks` with `TargetReconstruction.reflectionFromWords` and the already-proved
`TargetAuxiliaryPositive.auxiliaryPositive_proved`. -/
theorem reflection_of_wordComparisonBlocks
    {X : RawArray p N Z} {c : SU2 → ℝ} {β : ℕ → ℕ → ℝ} {m : ℕ}
    (hc : IsCutoff c) (hd : 0 < p m) (hN : ∀ᶠ n in atTop, Even (N m n).val)
    (B : WordComparisonBlocks X c β m)
    {φ : ℕ → ℕ} {S : ℕ → Word X.R → ℂ} (hφ : StrictMono φ) (hS : X.CutoffLimit c β φ S) :
    ∀ k (a : Fin k → ℂ) (w w' : Fin k → Word X.R),
      (∀ i, Separate (p m) (w i) ∧ InHalf (p m) (w i)) →
      (∀ i, List.Forall₂ (fun e e' => e'.1 = X.θ • e.1 ∧ ∀ x, e'.2 (flip x) = conj (e.2 x))
        (w i) (w' i).reverse) →
      ∃ r : ℝ, 0 ≤ r ∧ ∑ i, ∑ l, conj (a i) * a l * S m (w' i ++ w l) = r := by
  obtain ⟨C⟩ := wordComparison_of_blocks B
  exact reflectionFromWords TargetAuxiliaryPositive.auxiliaryPositive_proved
    c p N β Z X m hc hd hN C φ S hφ hS

/-- Exact reflection positivity of every cutoff limit at period `p m` from
`WordComparisonRateBlocks`. -/
theorem reflection_of_rate_blocks
    {X : RawArray p N Z} {c : SU2 → ℝ} {β : ℕ → ℕ → ℝ} {m : ℕ}
    (hc : IsCutoff c) (hd : 0 < p m) (hN : ∀ᶠ n in atTop, Even (N m n).val)
    (B : WordComparisonRateBlocks X c β m)
    {φ : ℕ → ℕ} {S : ℕ → Word X.R → ℂ} (hφ : StrictMono φ) (hS : X.CutoffLimit c β φ S) :
    ∀ k (a : Fin k → ℂ) (w w' : Fin k → Word X.R),
      (∀ i, Separate (p m) (w i) ∧ InHalf (p m) (w i)) →
      (∀ i, List.Forall₂ (fun e e' => e'.1 = X.θ • e.1 ∧ ∀ x, e'.2 (flip x) = conj (e.2 x))
        (w i) (w' i).reverse) →
      ∃ r : ℝ, 0 ≤ r ∧ ∑ i, ∑ l, conj (a i) * a l * S m (w' i ++ w l) = r := by
  obtain ⟨C⟩ := wordComparison_of_rate_blocks B
  exact reflectionFromWords TargetAuxiliaryPositive.auxiliaryPositive_proved
    c p N β Z X m hc hd hN C φ S hφ hS

/-- Exact reflection positivity of every cutoff limit at period `p m` from
`WordComparisonPartitionBlocks`. -/
theorem reflection_of_partition_blocks
    {X : RawArray p N Z} {c : SU2 → ℝ} {β : ℕ → ℕ → ℝ} {m : ℕ}
    (hc : IsCutoff c) (hd : 0 < p m) (hN : ∀ᶠ n in atTop, Even (N m n).val)
    (B : WordComparisonPartitionBlocks X c β m)
    {φ : ℕ → ℕ} {S : ℕ → Word X.R → ℂ} (hφ : StrictMono φ) (hS : X.CutoffLimit c β φ S) :
    ∀ k (a : Fin k → ℂ) (w w' : Fin k → Word X.R),
      (∀ i, Separate (p m) (w i) ∧ InHalf (p m) (w i)) →
      (∀ i, List.Forall₂ (fun e e' => e'.1 = X.θ • e.1 ∧ ∀ x, e'.2 (flip x) = conj (e.2 x))
        (w i) (w' i).reverse) →
      ∃ r : ℝ, 0 ≤ r ∧ ∑ i, ∑ l, conj (a i) * a l * S m (w' i ++ w l) = r := by
  obtain ⟨C⟩ := wordComparison_of_partition_blocks B
  exact reflectionFromWords TargetAuxiliaryPositive.auxiliaryPositive_proved
    c p N β Z X m hc hd hN C φ S hφ hS

end TargetManyComparison
