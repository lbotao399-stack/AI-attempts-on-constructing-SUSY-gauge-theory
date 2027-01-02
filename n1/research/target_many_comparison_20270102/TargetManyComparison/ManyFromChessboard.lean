import TargetBareTransport.Many
import TargetCellBounds.BoardPacket
import TargetSourceMoments.CumulantMoments
import TargetReconstruction.Statements.OneInputs

/-!
# Row 12 (`TargetBareTransport.many` / `OneArray.many`) from chessboard bounds and `SourceRecursion`

Closed, non-circular reductions deriving `TargetBareTransport.many p T` (and bridging into
`TargetReconstruction.OneArray.many`, `RawArray.Laws.many`, and `RawArray.Bounded`) from:

1. Per-insertion chessboard bounds `‖T m w‖ ≤ exp(C₀ * p m ^ 4) * ∏ e ∈ w, (B / ε ^ K) * sup_{k≤j} seminorm_k(0) e.2`
   (and single-seminorm variants).
2. `TargetReconstruction.Cells.Realization` witnesses (`target_cell_bounds_20261231`), via
   `TargetReconstruction.Cells.Realization.bound`, both directly for `T m w` and passed through
   `TargetBareTransport.bareLimit`.
3. Depth-uniform `TargetSourceMoments` connected bounds (`Finpartition` / Bell-number sums from
   `TargetReconstruction.Recursion.sourceRecursion`).

## Honesty / Non-circularity boundary on `bell`
`TargetSourceMoments.fullMoment_bound_sourceRecursion_weighted` yields a factor `bell w.length`.
For arbitrary word length `k` permitted only by torus packing `k ≲ (p m / ε)^4`,
`bell k ~ (k / log k)^k` contains a `(p m / ε)^4 log(p m)` term in the exponent and is NOT bounded
by `exp(C * p m ^ 4) * (C / ε ^ K)^k`. Accordingly:
* `bell_many_of_sourceRecursion_weighted` exposes `(bell w.length : ℝ)` explicitly without hiding it.
* `many_of_sourceRecursion_factorial_weighted` proves exact `TargetBareTransport.many p T` under an
  explicit `1 / w.length.factorial` normalization in the connected expansion, using the closed
  combinatorial theorem `bell_le_factorial : ∀ n, bell n ≤ n.factorial`.
* `many_of_sourceRecursion_compensated` proves exact `TargetBareTransport.many p T` under an
  explicit geometric-in-length prefactor bound replacing `bell w.length`.

No lattice estimate is proved here. No rotations, forward cone, or `LimitData` are assumed.
-/

set_option autoImplicit false

namespace TargetManyComparison

open Filter Finset
open TargetReconstruction TargetReconstruction.Cells TargetBareTransport TargetSourceMoments
open TargetReconstruction.Recursion Paper
open scoped Topology SchwartzMap

universe u

/-! ## 1. Helper lemmas for `TargetBareTransport.many` -/

/-- Separate the volume-exponential constant `C₀` and the per-insertion constant `C₁ ≥ 0`
into the single constant `C = max C₀ C₁` demanded by `TargetBareTransport.many`. -/
theorem many_of_split_const {V : Type} {p : ℕ → ℝ} {T : ℕ → Word V → ℂ}
    (h : ∀ A : Finset V, ∃ (C₀ C₁ : ℝ) (K j : ℕ), 0 ≤ C₁ ∧
      ∀ᶠ m in atTop, ∀ (ε : ℝ) (w : Word V),
        0 < ε → ε ≤ 1 → (∀ e ∈ w, e.1 ∈ A) → Apart (p m) ε w →
        (∀ e ∈ w, ∀ x ∈ tsupport e.2, ∀ μ, |x μ| ≤ p m / 2) →
          ‖T m w‖ ≤ Real.exp (C₀ * p m ^ 4) *
            (w.map fun e => C₁ / ε ^ K * (Finset.range (j + 1)).sup (SchwartzMap.seminorm ℂ 0) e.2).prod) :
    many p T := by
  intro A
  obtain ⟨C₀, C₁, K, j, hC₁, hev⟩ := h A
  let C : ℝ := max C₀ C₁
  refine ⟨C, K, j, hev.mono ?_⟩
  intro m hm ε w hε0 hε1 hA hap hbox
  have h1 := hm ε w hε0 hε1 hA hap hbox
  have hp4 : 0 ≤ p m ^ 4 := by
    have : p m ^ 4 = (p m ^ 2) ^ 2 := by ring
    rw [this]; exact sq_nonneg _
  have hexp : Real.exp (C₀ * p m ^ 4) ≤ Real.exp (C * p m ^ 4) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left C₀ C₁) hp4)
  have hprod_nn : 0 ≤
      (w.map fun e => C₁ / ε ^ K * (Finset.range (j + 1)).sup (SchwartzMap.seminorm ℂ 0) e.2).prod :=
    List.prod_nonneg fun y hy => by
      obtain ⟨e', _, rfl⟩ := List.mem_map.mp hy
      exact mul_nonneg (div_nonneg hC₁ (pow_nonneg hε0.le K)) (apply_nonneg _ _)
  have hprod :
      (w.map fun e => C₁ / ε ^ K * (Finset.range (j + 1)).sup (SchwartzMap.seminorm ℂ 0) e.2).prod ≤
      (w.map fun e => C / ε ^ K * (Finset.range (j + 1)).sup (SchwartzMap.seminorm ℂ 0) e.2).prod := by
    have aux : ∀ l : Word V,
        (l.map fun e => C₁ / ε ^ K * (Finset.range (j + 1)).sup (SchwartzMap.seminorm ℂ 0) e.2).prod ≤
        (l.map fun e => C / ε ^ K * (Finset.range (j + 1)).sup (SchwartzMap.seminorm ℂ 0) e.2).prod := by
      intro l
      induction l with
      | nil => simp
      | cons e ws ih =>
        simp only [List.map_cons, List.prod_cons]
        have hsup : 0 ≤ (Finset.range (j + 1)).sup (SchwartzMap.seminorm ℂ 0) e.2 :=
          apply_nonneg _ _
        have hf1 : 0 ≤ C₁ / ε ^ K * (Finset.range (j + 1)).sup (SchwartzMap.seminorm ℂ 0) e.2 :=
          mul_nonneg (div_nonneg hC₁ (pow_nonneg hε0.le K)) hsup
        have hf : C₁ / ε ^ K * (Finset.range (j + 1)).sup (SchwartzMap.seminorm ℂ 0) e.2 ≤
            C / ε ^ K * (Finset.range (j + 1)).sup (SchwartzMap.seminorm ℂ 0) e.2 :=
          mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right (le_max_right C₀ C₁) (pow_nonneg hε0.le K)) hsup
        have htail : 0 ≤
            (ws.map fun e' => C₁ / ε ^ K * (Finset.range (j + 1)).sup (SchwartzMap.seminorm ℂ 0) e'.2).prod :=
          List.prod_nonneg fun y hy => by
            obtain ⟨e', _, rfl⟩ := List.mem_map.mp hy
            exact mul_nonneg (div_nonneg hC₁ (pow_nonneg hε0.le K)) (apply_nonneg _ _)
        exact mul_le_mul hf ih htail (hf1.trans hf)
    exact aux w
  exact h1.trans (mul_le_mul hexp hprod hprod_nn (Real.exp_pos _).le)

private lemma list_map_prod_eq_fin_prod {α β : Type*} [CommMonoid β] (l : List α) (f : α → β) :
    (l.map f).prod = ∏ i : Fin l.length, f (l.get i) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, Fin.prod_univ_succ,
      List.get_eq_getElem]
    congr 1

private lemma word_sup_nonneg {V : Type} (j : ℕ) (e : V × Test) :
    0 ≤ (Finset.range (j + 1)).sup (SchwartzMap.seminorm ℂ 0) e.2 :=
  apply_nonneg _ _

/-! ## 2. Per-insertion chessboard bounds and `TargetCellBounds.Realization` -/

/-- Exact `TargetBareTransport.many p T` from per-insertion chessboard bounds with separate
volume constant `C₀` and per-insertion constant `B ≥ 0`. -/
theorem many_of_chessboard_bound {V : Type} {p : ℕ → ℝ} {T : ℕ → Word V → ℂ}
    (h : ∀ A : Finset V, ∃ (C₀ B : ℝ) (K j : ℕ), 0 ≤ B ∧
      ∀ᶠ m in atTop, ∀ (ε : ℝ) (w : Word V),
        0 < ε → ε ≤ 1 → (∀ e ∈ w, e.1 ∈ A) → Apart (p m) ε w →
        (∀ e ∈ w, ∀ x ∈ tsupport e.2, ∀ μ, |x μ| ≤ p m / 2) →
          ‖T m w‖ ≤ Real.exp (C₀ * p m ^ 4) *
            (w.map fun e => (B / ε ^ K) * (Finset.range (j + 1)).sup (SchwartzMap.seminorm ℂ 0) e.2).prod) :
    many p T :=
  many_of_split_const h

/-- Single-seminorm variant of `many_of_chessboard_bound`, upgrading `SchwartzMap.seminorm ℂ 0 j e.2`
to `(Finset.range (j + 1)).sup (SchwartzMap.seminorm ℂ 0) e.2`. -/
theorem many_of_single_seminorm_chessboard {V : Type} {p : ℕ → ℝ} {T : ℕ → Word V → ℂ}
    (h : ∀ A : Finset V, ∃ (C₀ B : ℝ) (K j : ℕ), 0 ≤ B ∧
      ∀ᶠ m in atTop, ∀ (ε : ℝ) (w : Word V),
        0 < ε → ε ≤ 1 → (∀ e ∈ w, e.1 ∈ A) → Apart (p m) ε w →
        (∀ e ∈ w, ∀ x ∈ tsupport e.2, ∀ μ, |x μ| ≤ p m / 2) →
          ‖T m w‖ ≤ Real.exp (C₀ * p m ^ 4) *
            (w.map fun e => (B / ε ^ K) * SchwartzMap.seminorm ℂ 0 j e.2).prod) :
    many p T := by
  refine many_of_split_const fun A => ?_
  obtain ⟨C₀, B, K, j, hB, hev⟩ := h A
  refine ⟨C₀, B, K, j, hB, hev.mono ?_⟩
  intro m hm ε w hε0 hε1 hA hap hbox
  refine (hm ε w hε0 hε1 hA hap hbox).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  have aux : ∀ l : Word V,
      (l.map fun e => (B / ε ^ K) * SchwartzMap.seminorm ℂ 0 j e.2).prod ≤
      (l.map fun e => (B / ε ^ K) * (Finset.range (j + 1)).sup (SchwartzMap.seminorm ℂ 0) e.2).prod := by
    intro l
    induction l with
    | nil => simp
    | cons e ws ih =>
      simp only [List.map_cons, List.prod_cons]
      have hle : SchwartzMap.seminorm ℂ 0 j e.2 ≤
          (Finset.range (j + 1)).sup (SchwartzMap.seminorm ℂ 0) e.2 :=
        Seminorm.le_def.mp
          (Finset.le_sup (f := SchwartzMap.seminorm ℂ 0) (Finset.mem_range.mpr (Nat.lt_succ_self j))) e.2
      have h1 : (B / ε ^ K) * SchwartzMap.seminorm ℂ 0 j e.2 ≤
          (B / ε ^ K) * (Finset.range (j + 1)).sup (SchwartzMap.seminorm ℂ 0) e.2 :=
        mul_le_mul_of_nonneg_left hle (div_nonneg hB (pow_nonneg hε0.le K))
      have h0 : 0 ≤ (B / ε ^ K) * SchwartzMap.seminorm ℂ 0 j e.2 :=
        mul_nonneg (div_nonneg hB (pow_nonneg hε0.le K)) (apply_nonneg _ _)
      have ht0 : 0 ≤ (ws.map fun e' => (B / ε ^ K) * SchwartzMap.seminorm ℂ 0 j e'.2).prod :=
        List.prod_nonneg fun y hy => by
          obtain ⟨e', _, rfl⟩ := List.mem_map.mp hy
          exact mul_nonneg (div_nonneg hB (pow_nonneg hε0.le K)) (apply_nonneg _ _)
      exact mul_le_mul h1 ih ht0 (h0.trans h1)
  exact aux w

private lemma realization_word_bound {V : Type} {C E B₀ ε : ℝ} {K j : ℕ} {w : Word V} {z : ℂ}
    (hC : 0 ≤ C) (hEC : 1 ≤ E * C) (hB₀ : 0 ≤ B₀) (hε0 : 0 < ε)
    (R : Realization
      (fun i : Fin w.length =>
        (B₀ / ε ^ K) * (Finset.range (j + 1)).sup (SchwartzMap.seminorm ℂ 0) (w.get i).2)
      C E z) :
    ‖z‖ ≤
      (w.map fun e =>
        ((E * C * B₀) / ε ^ K) * (Finset.range (j + 1)).sup (SchwartzMap.seminorm ℂ 0) e.2).prod := by
  have hb_nn : ∀ i : Fin w.length,
      0 ≤ (B₀ / ε ^ K) * (Finset.range (j + 1)).sup (SchwartzMap.seminorm ℂ 0) (w.get i).2 :=
    fun i => mul_nonneg (div_nonneg hB₀ (pow_nonneg hε0.le K)) (word_sup_nonneg j (w.get i))
  have hRb := R.bound hC hEC hb_nn
  have hprod :
      (E * C) ^ w.length *
        ∏ i : Fin w.length,
          (B₀ / ε ^ K) * (Finset.range (j + 1)).sup (SchwartzMap.seminorm ℂ 0) (w.get i).2 =
      (w.map fun e =>
        ((E * C * B₀) / ε ^ K) * (Finset.range (j + 1)).sup (SchwartzMap.seminorm ℂ 0) e.2).prod := by
    rw [list_map_prod_eq_fin_prod]
    have hpow : (E * C) ^ w.length = ∏ _i : Fin w.length, (E * C) := by
      simp [Finset.prod_const]
    rw [hpow, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by ring
  exact hRb.trans_eq hprod

/-- Exact `TargetBareTransport.many p T` directly from `TargetReconstruction.Cells.Realization`
witnesses (`target_cell_bounds_20261231`), with `C₀, C, E, B₀, K, j` independent of `m, ε, w`. -/
theorem many_of_cell_realizations {V : Type} {p : ℕ → ℝ} {T : ℕ → Word V → ℂ}
    (h : ∀ A : Finset V, ∃ (C₀ C E B₀ : ℝ) (K j : ℕ),
      0 ≤ C ∧ 1 ≤ E * C ∧ 0 ≤ B₀ ∧
      ∀ᶠ m in atTop, ∀ (ε : ℝ) (w : Word V),
        0 < ε → ε ≤ 1 → (∀ e ∈ w, e.1 ∈ A) → Apart (p m) ε w →
        (∀ e ∈ w, ∀ x ∈ tsupport e.2, ∀ μ, |x μ| ≤ p m / 2) →
          ∃ z : ℂ, ‖T m w‖ ≤ Real.exp (C₀ * p m ^ 4) * ‖z‖ ∧
            Nonempty (Realization
              (fun i : Fin w.length =>
                (B₀ / ε ^ K) * (Finset.range (j + 1)).sup (SchwartzMap.seminorm ℂ 0) (w.get i).2)
              C E z)) :
    many p T := by
  refine many_of_split_const fun A => ?_
  obtain ⟨C₀, C, E, B₀, K, j, hC, hEC, hB₀, hev⟩ := h A
  refine ⟨C₀, E * C * B₀, K, j, mul_nonneg (zero_le_one.trans hEC) hB₀, hev.mono ?_⟩
  intro m hm ε w hε0 hε1 hA hap hbox
  obtain ⟨z, hle, ⟨R⟩⟩ := hm ε w hε0 hε1 hA hap hbox
  exact hle.trans (mul_le_mul_of_nonneg_left (realization_word_bound hC hEC hB₀ hε0 R) (Real.exp_pos _).le)

/-- Pass uniform finite-cutoff per-insertion chessboard bounds through `TargetBareTransport.bareLimit`
to obtain `TargetBareTransport.many p T`. -/
theorem many_of_bareLimit_chessboard
    {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {c : SU2 → ℝ} {β : ℕ → ℕ → ℝ}
    {mix : ℕ → ℕ → Bare →ₗ[ℂ] Bare} {φ : ℕ → ℕ} {T : ℕ → Word Bare → ℂ}
    (lim : bareLimit p N c β mix φ T)
    (h : ∀ A : Finset Bare, ∃ (C₀ B : ℝ) (K j : ℕ), 0 ≤ B ∧
      ∀ᶠ m in atTop, ∀ (ε : ℝ) (w : Word Bare),
        0 < ε → ε ≤ 1 → (∀ e ∈ w, e.1 ∈ A) → Apart (p m) ε w →
        (∀ e ∈ w, ∀ x ∈ tsupport e.2, ∀ μ, |x μ| ≤ p m / 2) →
          ∀ᶠ n in atTop,
            ‖bareValue (p m) (β m (φ n)) c (N m (φ n)) (mix m (φ n)) w‖ ≤
              Real.exp (C₀ * p m ^ 4) *
                (w.map fun e => (B / ε ^ K) * (Finset.range (j + 1)).sup (SchwartzMap.seminorm ℂ 0) e.2).prod) :
    many p T := by
  refine many_of_chessboard_bound fun A => ?_
  obtain ⟨C₀, B, K, j, hB, hev⟩ := h A
  refine ⟨C₀, B, K, j, hB, hev.mono ?_⟩
  intro m hm ε w hε0 hε1 hA hap hbox
  exact le_of_tendsto (lim m w ⟨ε, hε0, hap⟩).norm (hm ε w hε0 hε1 hA hap hbox)

/-- Pass uniform finite-cutoff `TargetReconstruction.Cells.Realization` bounds through
`TargetBareTransport.bareLimit` to obtain `TargetBareTransport.many p T`. -/
theorem many_of_bareLimit_realizations
    {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {c : SU2 → ℝ} {β : ℕ → ℕ → ℝ}
    {mix : ℕ → ℕ → Bare →ₗ[ℂ] Bare} {φ : ℕ → ℕ} {T : ℕ → Word Bare → ℂ}
    (lim : bareLimit p N c β mix φ T)
    (h : ∀ A : Finset Bare, ∃ (C₀ C E B₀ : ℝ) (K j : ℕ),
      0 ≤ C ∧ 1 ≤ E * C ∧ 0 ≤ B₀ ∧
      ∀ᶠ m in atTop, ∀ (ε : ℝ) (w : Word Bare),
        0 < ε → ε ≤ 1 → (∀ e ∈ w, e.1 ∈ A) → Apart (p m) ε w →
        (∀ e ∈ w, ∀ x ∈ tsupport e.2, ∀ μ, |x μ| ≤ p m / 2) →
          ∀ᶠ n in atTop,
            ∃ z : ℂ,
              ‖bareValue (p m) (β m (φ n)) c (N m (φ n)) (mix m (φ n)) w‖ ≤
                Real.exp (C₀ * p m ^ 4) * ‖z‖ ∧
              Nonempty (Realization
                (fun i : Fin w.length =>
                  (B₀ / ε ^ K) * (Finset.range (j + 1)).sup (SchwartzMap.seminorm ℂ 0) (w.get i).2)
                C E z)) :
    many p T := by
  refine many_of_split_const fun A => ?_
  obtain ⟨C₀, C, E, B₀, K, j, hC, hEC, hB₀, hev⟩ := h A
  refine ⟨C₀, E * C * B₀, K, j, mul_nonneg (zero_le_one.trans hEC) hB₀, hev.mono ?_⟩
  intro m hm ε w hε0 hε1 hA hap hbox
  refine le_of_tendsto (lim m w ⟨ε, hε0, hap⟩).norm ((hm ε w hε0 hε1 hA hap hbox).mono ?_)
  rintro n ⟨z, hle, ⟨R⟩⟩
  exact hle.trans (mul_le_mul_of_nonneg_left (realization_word_bound hC hEC hB₀ hε0 R) (Real.exp_pos _).le)

/-! ## 3. Bell-number bound `bell n ≤ n!` -/

private def pullFin {n : ℕ} (P : Finset (Fin (n + 1))) : Finset (Fin n) :=
  Finset.univ.filter fun x => Fin.castSucc x ∈ P

private lemma mem_pullFin {n : ℕ} {P : Finset (Fin (n + 1))} {x : Fin n} :
    x ∈ pullFin P ↔ Fin.castSucc x ∈ P := by
  simp [pullFin]

private lemma eq_of_pullFin_eq {n : ℕ} {P Q : Finset (Fin (n + 1))}
    (hP : Fin.last n ∉ P) (hQ : Fin.last n ∉ Q) (h : pullFin P = pullFin Q) :
    P = Q := by
  ext y
  refine Fin.lastCases ?_ ?_ y
  · exact iff_of_false hP hQ
  · intro x
    have := Finset.ext_iff.mp h x
    simpa only [mem_pullFin] using this

private lemma bell_succ_le_sum (n : ℕ) :
    bell (n + 1) ≤ ∑ S : Finset (Fin n), bell S.card := by
  classical
  let last : Fin (n + 1) := Fin.last n
  let outSet (π : Finpartition (Finset.univ : Finset (Fin (n + 1)))) : Finset (Fin n) :=
    Finset.univ.filter fun x => Fin.castSucc x ∉ π.part last
  have hlast_not_mem (π : Finpartition (Finset.univ : Finset (Fin (n + 1))))
      {P : Finset (Fin (n + 1))} (hP : P ∈ π.parts.erase (π.part last)) :
      last ∉ P := by
    intro hl
    have hPmem : P ∈ π.parts := Finset.mem_of_mem_erase hP
    have heq : π.part last = P := π.part_eq_of_mem hPmem hl
    exact (Finset.mem_erase.mp hP).1 heq.symm
  let restr (π : Finpartition (Finset.univ : Finset (Fin (n + 1)))) : Finpartition (outSet π) :=
    { parts := (π.parts.erase (π.part last)).image pullFin
      supIndep := by
        rw [Finset.supIndep_iff_pairwiseDisjoint]
        intro A hA B hB hne
        obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hA
        obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hB
        have hPQ : P ≠ Q := fun e => hne (congrArg pullFin e)
        have hdisj : Disjoint P Q :=
          π.supIndep.pairwiseDisjoint (Finset.mem_of_mem_erase hP) (Finset.mem_of_mem_erase hQ) hPQ
        change Disjoint (pullFin P) (pullFin Q)
        rw [Finset.disjoint_left]
        intro x hxP hxQ
        exact Finset.disjoint_left.mp hdisj (mem_pullFin.mp hxP) (mem_pullFin.mp hxQ)
      sup_parts := by
        ext x
        simp only [Finset.mem_sup, Finset.mem_image, outSet,
          Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨_, ⟨P, hP, rfl⟩, hxP⟩ hxl
          have hPmem : P ∈ π.parts := Finset.mem_of_mem_erase hP
          have hxP' : Fin.castSucc x ∈ P := mem_pullFin.mp hxP
          have h1 : π.part (Fin.castSucc x) = P := π.part_eq_of_mem hPmem hxP'
          have h2 : π.part (Fin.castSucc x) = π.part last :=
            π.part_eq_of_mem (π.part_mem.mpr (Finset.mem_univ last)) hxl
          exact (Finset.mem_erase.mp hP).1 (h1.symm.trans h2)
        · intro hxn
          refine ⟨pullFin (π.part (Fin.castSucc x)),
            ⟨π.part (Fin.castSucc x), Finset.mem_erase.mpr ⟨?_, π.part_mem.mpr (Finset.mem_univ _)⟩, rfl⟩,
            mem_pullFin.mpr (π.mem_part_self.mpr (Finset.mem_univ _))⟩
          intro heq
          exact hxn (heq ▸ π.mem_part_self.mpr (Finset.mem_univ _))
      bot_notMem := by
        intro hbot
        obtain ⟨P, hP, hPempty⟩ := Finset.mem_image.mp hbot
        have hP0 : P = ∅ := eq_of_pullFin_eq (hlast_not_mem π hP) (by simp)
          (by simpa [pullFin] using hPempty)
        have hPmem : P ∈ π.parts := Finset.mem_of_mem_erase hP
        rw [hP0] at hPmem
        exact π.bot_notMem hPmem }
  let encode (π : Finpartition (Finset.univ : Finset (Fin (n + 1)))) :
      Σ S : Finset (Fin n), Finpartition S :=
    ⟨outSet π, restr π⟩
  have hinj : Function.Injective encode := by
    intro π₁ π₂ heq
    have hS : outSet π₁ = outSet π₂ := congrArg Sigma.fst heq
    have hpart_last : π₁.part last = π₂.part last := by
      ext y
      refine Fin.lastCases ?_ ?_ y
      · exact iff_of_true (π₁.mem_part_self.mpr (Finset.mem_univ last))
          (π₂.mem_part_self.mpr (Finset.mem_univ last))
      · intro x
        have := Finset.ext_iff.mp hS x
        simp only [outSet, Finset.mem_filter, Finset.mem_univ, true_and] at this
        exact not_iff_not.mp this
    have hparts_img : (π₁.parts.erase (π₁.part last)).image pullFin =
        (π₂.parts.erase (π₂.part last)).image pullFin := by
      rcases Sigma.mk.inj_iff.mp heq with ⟨hS', hR'⟩
      have hgen : ∀ (S₁ S₂ : Finset (Fin n)) (R₁ : Finpartition S₁) (R₂ : Finpartition S₂),
          S₁ = S₂ → HEq R₁ R₂ → R₁.parts = R₂.parts := by
        intro S₁ S₂ R₁ R₂ hSe hRe
        subst hSe
        exact congrArg Finpartition.parts (eq_of_heq hRe)
      exact hgen _ _ (restr π₁) (restr π₂) hS' hR'
    have hsub : ∀ (a b : Finpartition (Finset.univ : Finset (Fin (n + 1)))),
        a.part last = b.part last →
        (a.parts.erase (a.part last)).image pullFin = (b.parts.erase (b.part last)).image pullFin →
        a.parts ⊆ b.parts := by
      intro a b hpl hpi P hP
      by_cases hPl : P = a.part last
      · rw [hPl, hpl]; exact b.part_mem.mpr (Finset.mem_univ last)
      · have hPe : P ∈ a.parts.erase (a.part last) := Finset.mem_erase.mpr ⟨hPl, hP⟩
        have hmem : pullFin P ∈ (b.parts.erase (b.part last)).image pullFin := by
          rw [← hpi]; exact Finset.mem_image_of_mem _ hPe
        obtain ⟨Q, hQ, hQP⟩ := Finset.mem_image.mp hmem
        have hPQ : P = Q := eq_of_pullFin_eq (hlast_not_mem a hPe) (hlast_not_mem b hQ) hQP.symm
        exact hPQ ▸ Finset.mem_of_mem_erase hQ
    apply Finpartition.ext
    exact Finset.Subset.antisymm (hsub π₁ π₂ hpart_last hparts_img)
      (hsub π₂ π₁ hpart_last.symm hparts_img.symm)
  calc
    bell (n + 1) = Fintype.card (Finpartition (Finset.univ : Finset (Fin (n + 1)))) := rfl
    _ ≤ Fintype.card (Σ S : Finset (Fin n), Finpartition S) := Fintype.card_le_of_injective encode hinj
    _ = ∑ S : Finset (Fin n), Fintype.card (Finpartition S) := Fintype.card_sigma
    _ = ∑ S : Finset (Fin n), bell S.card :=
      Finset.sum_congr rfl fun S _ => card_finpartition_eq_bell S

private lemma bell_succ_le_choose_sum (n : ℕ) :
    bell (n + 1) ≤ ∑ j ∈ Finset.range (n + 1), n.choose j * bell j := by
  refine (bell_succ_le_sum n).trans_eq ?_
  have hmaps : ∀ S ∈ (Finset.univ : Finset (Finset (Fin n))), S.card ∈ Finset.range (n + 1) := by
    intro S _
    rw [Finset.mem_range]
    have := Finset.card_le_univ S
    simp only [Fintype.card_fin] at this
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hcongr :
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = j), bell S.card =
      ∑ _S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = j), bell j :=
    Finset.sum_congr rfl fun S hS => by rw [(Finset.mem_filter.mp hS).2]
  rw [hcongr, Finset.sum_const, smul_eq_mul]
  congr 1
  have hfilt : (Finset.univ.filter fun S : Finset (Fin n) => S.card = j) =
      Finset.powersetCard j (Finset.univ : Finset (Fin n)) := by
    ext S; simp [Finset.mem_powersetCard]
  rw [hfilt, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private lemma bell_zero_eq_one : bell 0 = 1 := by
  unfold bell
  have hempty : ∀ π : Finpartition (Finset.univ : Finset (Fin 0)), π.parts = ∅ := by
    intro π
    rw [Finset.eq_empty_iff_forall_notMem]
    intro P hP
    have hP0 : P = ∅ := Finset.eq_empty_of_isEmpty P
    rw [hP0] at hP
    exact π.bot_notMem hP
  haveI : Unique (Finpartition (Finset.univ : Finset (Fin 0))) :=
    { default := ⊥
      uniq := fun π => Finpartition.ext ((hempty π).trans (hempty ⊥).symm) }
  exact Fintype.card_unique

private lemma two_pow_pred_le_factorial : ∀ r : ℕ, 1 ≤ r → 2 ^ (r - 1) ≤ r.factorial
  | 0, h => absurd h (by omega)
  | 1, _ => by norm_num
  | r + 2, _ => by
    have ih := two_pow_pred_le_factorial (r + 1) (by omega)
    calc
      2 ^ (r + 2 - 1) = 2 * 2 ^ r := by rw [show r + 2 - 1 = r + 1 by omega, pow_succ']
      _ ≤ (r + 2) * (r + 1).factorial := Nat.mul_le_mul (by omega) ih
      _ = (r + 2).factorial := (Nat.factorial_succ (r + 1)).symm

private lemma sum_inv_factorial_le_three (n : ℕ) :
    ∑ r ∈ Finset.range (n + 1), (1 : ℝ) / (r.factorial : ℝ) ≤ 3 := by
  rw [Finset.sum_range_succ']
  simp only [Nat.factorial_zero, Nat.cast_one, div_one]
  have hgeom : ∀ k : ℕ, ∑ r ∈ Finset.range k, (1 / 2 : ℝ) ^ r ≤ 2 := by
    intro k
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [Finset.sum_range_succ']
      have hhalf : ∑ r ∈ Finset.range k, (1 / 2 : ℝ) ^ (r + 1) =
          (1 / 2 : ℝ) * ∑ r ∈ Finset.range k, (1 / 2 : ℝ) ^ r := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun r _ => by rw [pow_succ']
      rw [pow_zero, hhalf]
      linarith
  have hsum : ∑ r ∈ Finset.range n, (1 : ℝ) / ((r + 1).factorial : ℝ) ≤
      ∑ r ∈ Finset.range n, (1 / 2 : ℝ) ^ r := by
    refine Finset.sum_le_sum fun r _ => ?_
    have hpow : (2 ^ r : ℝ) ≤ ((r + 1).factorial : ℝ) := by
      exact_mod_cast two_pow_pred_le_factorial (r + 1) (by omega)
    have h1 : (1 : ℝ) / ((r + 1).factorial : ℝ) ≤ (1 : ℝ) / (2 ^ r : ℝ) :=
      one_div_le_one_div_of_le (by positivity) hpow
    simpa only [one_div, inv_pow] using h1
  linarith [hgeom n]

/-- Exact combinatorial bound `bell n ≤ n!` for every `n : ℕ`. -/
theorem bell_le_factorial : ∀ n : ℕ, bell n ≤ n.factorial := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [bell_zero_eq_one]
    | 1 =>
      have := bell_succ_le_choose_sum 0
      simp [bell_zero_eq_one] at this
      exact this
    | 2 =>
      have h1 : bell 1 ≤ 1 := ih 1 (by omega)
      have := bell_succ_le_choose_sum 1
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.choose_zero_right, Nat.choose_self, one_mul, bell_zero_eq_one] at this
      show bell 2 ≤ 2
      have h2 : bell 2 ≤ 1 + bell 1 := this
      omega
    | k + 3 =>
      have hrec := bell_succ_le_choose_sum (k + 2)
      suffices hreal : (bell (k + 3) : ℝ) ≤ ((k + 3).factorial : ℝ) by exact_mod_cast hreal
      have h1 : (bell (k + 3) : ℝ) ≤
          ∑ j ∈ Finset.range (k + 3), ((k + 2).choose j : ℝ) * (bell j : ℝ) := by
        exact_mod_cast hrec
      have h2 : ∑ j ∈ Finset.range (k + 3), ((k + 2).choose j : ℝ) * (bell j : ℝ) ≤
          ∑ j ∈ Finset.range (k + 3), ((k + 2).choose j : ℝ) * (j.factorial : ℝ) :=
        Finset.sum_le_sum fun j hj => by
          have hjlt : j < k + 3 := Finset.mem_range.mp hj
          exact mul_le_mul_of_nonneg_left (by exact_mod_cast ih j hjlt) (Nat.cast_nonneg _)
      have h3 : ∑ j ∈ Finset.range (k + 3), ((k + 2).choose j : ℝ) * (j.factorial : ℝ) =
          ((k + 2).factorial : ℝ) *
            ∑ j ∈ Finset.range (k + 3), (1 : ℝ) / (((k + 2 - j).factorial) : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjle : j ≤ k + 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hch : ((k + 2).choose j : ℝ) * (j.factorial : ℝ) * ((k + 2 - j).factorial : ℝ) =
            ((k + 2).factorial : ℝ) := by
          exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjle
        have hpos : (0 : ℝ) < ((k + 2 - j).factorial : ℝ) := by
          exact_mod_cast Nat.factorial_pos (k + 2 - j)
        field_simp [hpos.ne']
        exact hch
      have hrev :
          ∑ j ∈ Finset.range (k + 3), (1 : ℝ) / (((k + 2 - j).factorial) : ℝ) =
          ∑ r ∈ Finset.range (k + 3), (1 : ℝ) / (r.factorial : ℝ) :=
        Finset.sum_range_reflect (fun r => (1 : ℝ) / (r.factorial : ℝ)) (k + 3)
      have hbound : ∑ r ∈ Finset.range (k + 3), (1 : ℝ) / (r.factorial : ℝ) ≤ 3 :=
        sum_inv_factorial_le_three (k + 2)
      calc
        (bell (k + 3) : ℝ)
            ≤ ((k + 2).factorial : ℝ) * 3 := by
              calc
                (bell (k + 3) : ℝ)
                    ≤ ((k + 2).factorial : ℝ) *
                        ∑ r ∈ Finset.range (k + 3), (1 : ℝ) / (r.factorial : ℝ) := by
                      rw [← hrev, ← h3]; exact h1.trans h2
                _ ≤ ((k + 2).factorial : ℝ) * 3 :=
                      mul_le_mul_of_nonneg_left hbound (Nat.cast_nonneg _)
        _ ≤ ((k + 2).factorial : ℝ) * ((k + 3 : ℕ) : ℝ) :=
              mul_le_mul_of_nonneg_left (by exact_mod_cast (by omega : 3 ≤ k + 3)) (Nat.cast_nonneg _)
        _ = ((k + 3).factorial : ℝ) := by
              rw [Nat.factorial_succ (k + 2)]; push_cast; ring

/-! ## 4. Depth-uniform `TargetSourceMoments` reductions for Row 12 -/

/-- **Honest `TargetSourceMoments` Bell-weighted bound for Row 12.**
Given depth-uniform `SourceRecursion` instances on `Fin w.length` with a single schedule constant
`C_sched` (chosen before `m, ε, w`!) and level-`lvl` factor controlled by
`A.M lvl ^ (A.e univ + ε_loss) ≤ exp(C_M * p m ^ 4) * C_M' ^ w.length`,
`‖T m w‖` obeys the exact `many` bound multiplied by the **explicit** `(bell w.length : ℝ)` factor.
This theorem does NOT hide or discard `bell w.length`. -/
theorem bell_many_of_sourceRecursion_weighted {V : Type} {p : ℕ → ℝ} {T : ℕ → Word V → ℂ}
    (h : ∀ Aset : Finset V,
      ∃ (C₀ C₁ C_sched : ℝ) (K j : ℕ), 0 ≤ C₁ ∧ 1 ≤ C_sched ∧
        ∀ᶠ m in atTop, ∀ (ε : ℝ) (w : Word V),
          0 < ε → ε ≤ 1 → (∀ e ∈ w, e.1 ∈ Aset) → Apart (p m) ε w →
          (∀ e ∈ w, ∀ x ∈ tsupport e.2, ∀ μ, |x μ| ≤ p m / 2) →
            ((∃ e ∈ w, e.2 = 0) → T m w = 0) ∧
            (∀ (_hpos : ∀ i : Fin w.length,
                0 < (Finset.range (j + 1)).sup (SchwartzMap.seminorm ℂ 0) (w.get i).2),
              ∃ (A : Schedule (Fin w.length)) (_hA : A.Admissible)
                (ε_loss : ℝ), 0 < ε_loss ∧ ε_loss ≤ 1 / 10 ∧
              (∀ (N' : ℕ) (X' : Maps.{u} (Fin w.length)),
                (∀ J : Finset (Fin w.length), J.Nonempty → A.r J ≤ N') → X'.Bounded A N' →
                ∀ (w' : Fin w.length → ℝ), (∀ i, 0 < w' i) →
                ∀ (st : ∀ J : Finset (Fin w.length), X'.V (A.r J) J),
                  (∀ J : Finset (Fin w.length), J.Nonempty → ‖st J‖ ≤ A.c₀ * ∏ i ∈ J, w' i) →
                ∀ (Y' : X'.Solution A N' st) (I : Finset (Fin w.length)) (s : ℕ), s ≤ N' →
                  normFullMoment (Y'.G s) I ≤
                    (bell I.card : ℝ) * C_sched ^ I.card *
                      A.M s ^ (A.e I + ε_loss) * ∏ i ∈ I, w' i) ∧
              ∃ (lvl N_n : ℕ) (X : Maps.{u} (Fin w.length)) (Bpref C_m : ℝ),
                0 ≤ Bpref ∧ 0 ≤ C_m ∧
                (∀ J : Finset (Fin w.length), J.Nonempty → A.r J ≤ N_n) ∧
                lvl ≤ N_n ∧ X.Bounded A N_n ∧
                Bpref * A.M lvl ^ (A.e Finset.univ + ε_loss) ≤
                  Real.exp (C₀ * p m ^ 4) * C_m ^ w.length ∧
                C_sched * C_m ≤ C₁ ∧
                let wt : Fin w.length → ℝ := fun i =>
                  (Finset.range (j + 1)).sup (SchwartzMap.seminorm ℂ 0) (w.get i).2 / ε ^ K
                ∃ (start : ∀ J : Finset (Fin w.length), X.V (A.r J) J),
                  (∀ J : Finset (Fin w.length), J.Nonempty → ‖start J‖ ≤ A.c₀ * ∏ i ∈ J, wt i) ∧
                  ∃ (Y : X.Solution A N_n start)
                    (f : Finpartition (Finset.univ : Finset (Fin w.length)) → ℂ),
                    T m w = ∑ π : Finpartition (Finset.univ : Finset (Fin w.length)), f π ∧
                    ∀ π, ‖f π‖ ≤ Bpref * ∏ J ∈ π.parts, ‖Y.G lvl J‖)) :
    ∀ Aset : Finset V, ∃ (C : ℝ) (K j : ℕ), 0 ≤ C ∧
      ∀ᶠ m in atTop, ∀ (ε : ℝ) (w : Word V),
        0 < ε → ε ≤ 1 → (∀ e ∈ w, e.1 ∈ Aset) → Apart (p m) ε w →
        (∀ e ∈ w, ∀ x ∈ tsupport e.2, ∀ μ, |x μ| ≤ p m / 2) →
          ‖T m w‖ ≤ Real.exp (C * p m ^ 4) * (bell w.length : ℝ) *
            (w.map fun e => C / ε ^ K * (Finset.range (j + 1)).sup (SchwartzMap.seminorm ℂ 0) e.2).prod := by
  intro Aset
  obtain ⟨C₀, C₁, C_sched, K, j, hC₁, hCs, hev⟩ := h Aset
  let C : ℝ := max C₀ C₁
  refine ⟨C, K, j, hC₁.trans (le_max_right C₀ C₁), hev.mono ?_⟩
  intro m hm ε w hε0 hε1 hA hap hbox
  obtain ⟨hzero, hmain⟩ := hm ε w hε0 hε1 hA hap hbox
  have hRHS_nn : 0 ≤ Real.exp (C * p m ^ 4) * (bell w.length : ℝ) *
      (w.map fun e => C / ε ^ K * (Finset.range (j + 1)).sup (SchwartzMap.seminorm ℂ 0) e.2).prod :=
    mul_nonneg (mul_nonneg (Real.exp_pos _).le (Nat.cast_nonneg _))
      (List.prod_nonneg fun y hy => by
        obtain ⟨e', _, rfl⟩ := List.mem_map.mp hy
        exact mul_nonneg (div_nonneg (hC₁.trans (le_max_right _ _)) (pow_nonneg hε0.le K))
          (word_sup_nonneg j e'))
  by_cases hpos : ∀ i : Fin w.length,
      0 < (Finset.range (j + 1)).sup (SchwartzMap.seminorm ℂ 0) (w.get i).2
  · obtain ⟨A, _hA, ε_loss, _hε0, _hε1, hsched, lvl, N_n, X, Bpref, C_m, hBpref, hCm,
      href, hlvl, hX, hMbound, hCmul, start, hsmall, Y, f, heq, hbound⟩ := hmain hpos
    let wt : Fin w.length → ℝ := fun i =>
      (Finset.range (j + 1)).sup (SchwartzMap.seminorm ℂ 0) (w.get i).2 / ε ^ K
    have hwt : ∀ i, 0 < wt i := fun i => div_pos (hpos i) (pow_pos hε0 K)
    have hmom := hsched N_n X href hX wt hwt start hsmall Y Finset.univ lvl hlvl
    simp only [Finset.card_univ, Fintype.card_fin] at hmom
    have h1 : ‖T m w‖ ≤ Bpref * ((bell w.length : ℝ) * C_sched ^ w.length *
        A.M lvl ^ (A.e Finset.univ + ε_loss) * ∏ i : Fin w.length, wt i) := by
      rw [heq]
      exact (norm_cumulantSum_le (Y.G lvl) Bpref f hbound).trans
        (mul_le_mul_of_nonneg_left hmom hBpref)
    have hp4 : 0 ≤ p m ^ 4 := by
      have : p m ^ 4 = (p m ^ 2) ^ 2 := by ring
      rw [this]; exact sq_nonneg _
    have hexp : Real.exp (C₀ * p m ^ 4) ≤ Real.exp (C * p m ^ 4) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left C₀ C₁) hp4)
    have hprod_le :
        (C_sched * C_m) ^ w.length * ∏ i : Fin w.length, wt i ≤
        (w.map fun e => C / ε ^ K * (Finset.range (j + 1)).sup (SchwartzMap.seminorm ℂ 0) e.2).prod := by
      rw [list_map_prod_eq_fin_prod]
      have hpow : (C_sched * C_m) ^ w.length = ∏ _i : Fin w.length, (C_sched * C_m) := by
        simp [Finset.prod_const]
      rw [hpow, ← Finset.prod_mul_distrib]
      refine Finset.prod_le_prod (fun i _ => mul_nonneg (mul_nonneg (zero_le_one.trans hCs) hCm) (hwt i).le)
        fun i _ => ?_
      have hsup_nn := word_sup_nonneg j (w.get i)
      dsimp only [wt]
      have hle : C_sched * C_m ≤ C := hCmul.trans (le_max_right C₀ C₁)
      have := mul_le_mul_of_nonneg_right hle (div_nonneg hsup_nn (pow_nonneg hε0.le K))
      simpa only [mul_div_assoc', div_mul_eq_mul_div] using this
    calc
      ‖T m w‖
          ≤ (Bpref * A.M lvl ^ (A.e Finset.univ + ε_loss)) * (bell w.length : ℝ) *
              (C_sched ^ w.length * ∏ i : Fin w.length, wt i) :=
            h1.trans_eq (by ring)
      _ ≤ (Real.exp (C₀ * p m ^ 4) * C_m ^ w.length) * (bell w.length : ℝ) *
              (C_sched ^ w.length * ∏ i : Fin w.length, wt i) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hMbound (Nat.cast_nonneg _))
              (mul_nonneg (pow_nonneg (zero_le_one.trans hCs) _) (Finset.prod_nonneg fun i _ => (hwt i).le))
      _ = Real.exp (C₀ * p m ^ 4) * (bell w.length : ℝ) *
            ((C_sched * C_m) ^ w.length * ∏ i : Fin w.length, wt i) := by
            rw [mul_pow]; ring
      _ ≤ Real.exp (C * p m ^ 4) * (bell w.length : ℝ) *
            (w.map fun e => C / ε ^ K * (Finset.range (j + 1)).sup (SchwartzMap.seminorm ℂ 0) e.2).prod := by
            refine mul_le_mul
              (mul_le_mul_of_nonneg_right hexp (Nat.cast_nonneg _))
              hprod_le
              (mul_nonneg (pow_nonneg (mul_nonneg (zero_le_one.trans hCs) hCm) _)
                (Finset.prod_nonneg fun i _ => (hwt i).le))
              (mul_nonneg (Real.exp_pos _).le (Nat.cast_nonneg _))
  · push Not at hpos
    obtain ⟨i₀, hi₀⟩ := hpos
    have hsup0 : (Finset.range (j + 1)).sup (SchwartzMap.seminorm ℂ 0) (w.get i₀).2 = 0 :=
      le_antisymm hi₀ (word_sup_nonneg j (w.get i₀))
    have h0 : SchwartzMap.seminorm ℂ 0 0 (w.get i₀).2 = 0 := by
      have hle : SchwartzMap.seminorm ℂ 0 0 (w.get i₀).2 ≤
          (Finset.range (j + 1)).sup (SchwartzMap.seminorm ℂ 0) (w.get i₀).2 :=
        Seminorm.le_def.mp
          (Finset.le_sup (f := SchwartzMap.seminorm ℂ 0) (Finset.mem_range.mpr (Nat.zero_lt_succ j)))
          (w.get i₀).2
      exact le_antisymm (hle.trans_eq hsup0) (apply_nonneg _ _)
    have he0 : (w.get i₀).2 = 0 := by
      ext x
      have hx : ‖(w.get i₀).2 x‖ ≤ SchwartzMap.seminorm ℂ 0 0 (w.get i₀).2 := by
        simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero] using
          SchwartzMap.le_seminorm ℂ 0 0 (w.get i₀).2 x
      rw [h0] at hx
      simpa using norm_le_zero_iff.mp hx
    rw [hzero ⟨w.get i₀, List.get_mem w i₀, he0⟩, norm_zero]
    exact hRHS_nn

/-- **Exact `TargetBareTransport.many p T` from `TargetSourceMoments` with factorial-normalized
connected expansion.** Uses `bell_le_factorial : ∀ n, bell n ≤ n.factorial` so that the
`1 / w.length.factorial` factor cancels `bell w.length` completely with no loss. -/
theorem many_of_sourceRecursion_factorial_weighted {V : Type} {p : ℕ → ℝ} {T : ℕ → Word V → ℂ}
    (h : ∀ Aset : Finset V,
      ∃ (C₀ C₁ C_sched : ℝ) (K j : ℕ), 0 ≤ C₁ ∧ 1 ≤ C_sched ∧
        ∀ᶠ m in atTop, ∀ (ε : ℝ) (w : Word V),
          0 < ε → ε ≤ 1 → (∀ e ∈ w, e.1 ∈ Aset) → Apart (p m) ε w →
          (∀ e ∈ w, ∀ x ∈ tsupport e.2, ∀ μ, |x μ| ≤ p m / 2) →
            ((∃ e ∈ w, e.2 = 0) → T m w = 0) ∧
            (∀ (_hpos : ∀ i : Fin w.length,
                0 < (Finset.range (j + 1)).sup (SchwartzMap.seminorm ℂ 0) (w.get i).2),
              ∃ (A : Schedule (Fin w.length)) (_hA : A.Admissible)
                (ε_loss : ℝ), 0 < ε_loss ∧ ε_loss ≤ 1 / 10 ∧
              (∀ (N' : ℕ) (X' : Maps.{u} (Fin w.length)),
                (∀ J : Finset (Fin w.length), J.Nonempty → A.r J ≤ N') → X'.Bounded A N' →
                ∀ (w' : Fin w.length → ℝ), (∀ i, 0 < w' i) →
                ∀ (st : ∀ J : Finset (Fin w.length), X'.V (A.r J) J),
                  (∀ J : Finset (Fin w.length), J.Nonempty → ‖st J‖ ≤ A.c₀ * ∏ i ∈ J, w' i) →
                ∀ (Y' : X'.Solution A N' st) (I : Finset (Fin w.length)) (s : ℕ), s ≤ N' →
                  normFullMoment (Y'.G s) I ≤
                    (bell I.card : ℝ) * C_sched ^ I.card *
                      A.M s ^ (A.e I + ε_loss) * ∏ i ∈ I, w' i) ∧
              ∃ (lvl N_n : ℕ) (X : Maps.{u} (Fin w.length)) (Bpref C_m : ℝ),
                0 ≤ Bpref ∧ 0 ≤ C_m ∧
                (∀ J : Finset (Fin w.length), J.Nonempty → A.r J ≤ N_n) ∧
                lvl ≤ N_n ∧ X.Bounded A N_n ∧
                Bpref * A.M lvl ^ (A.e Finset.univ + ε_loss) ≤
                  Real.exp (C₀ * p m ^ 4) * C_m ^ w.length ∧
                C_sched * C_m ≤ C₁ ∧
                let wt : Fin w.length → ℝ := fun i =>
                  (Finset.range (j + 1)).sup (SchwartzMap.seminorm ℂ 0) (w.get i).2 / ε ^ K
                ∃ (start : ∀ J : Finset (Fin w.length), X.V (A.r J) J),
                  (∀ J : Finset (Fin w.length), J.Nonempty → ‖start J‖ ≤ A.c₀ * ∏ i ∈ J, wt i) ∧
                  ∃ (Y : X.Solution A N_n start)
                    (f : Finpartition (Finset.univ : Finset (Fin w.length)) → ℂ),
                    T m w = ∑ π : Finpartition (Finset.univ : Finset (Fin w.length)), f π ∧
                    ∀ π, ‖f π‖ ≤
                      (Bpref / (w.length.factorial : ℝ)) * ∏ J ∈ π.parts, ‖Y.G lvl J‖)) :
    many p T := by
  refine many_of_split_const fun Aset => ?_
  obtain ⟨C₀, C₁, C_sched, K, j, hC₁, hCs, hev⟩ := h Aset
  refine ⟨C₀, C₁, K, j, hC₁, hev.mono ?_⟩
  intro m hm ε w hε0 hε1 hA hap hbox
  obtain ⟨hzero, hmain⟩ := hm ε w hε0 hε1 hA hap hbox
  have hRHS_nn : 0 ≤ Real.exp (C₀ * p m ^ 4) *
      (w.map fun e => C₁ / ε ^ K * (Finset.range (j + 1)).sup (SchwartzMap.seminorm ℂ 0) e.2).prod :=
    mul_nonneg (Real.exp_pos _).le
      (List.prod_nonneg fun y hy => by
        obtain ⟨e', _, rfl⟩ := List.mem_map.mp hy
        exact mul_nonneg (div_nonneg hC₁ (pow_nonneg hε0.le K)) (word_sup_nonneg j e'))
  by_cases hpos : ∀ i : Fin w.length,
      0 < (Finset.range (j + 1)).sup (SchwartzMap.seminorm ℂ 0) (w.get i).2
  · obtain ⟨A, _hA, ε_loss, _hε0, _hε1, hsched, lvl, N_n, X, Bpref, C_m, hBpref, hCm,
      href, hlvl, hX, hMbound, hCmul, start, hsmall, Y, f, heq, hbound⟩ := hmain hpos
    let wt : Fin w.length → ℝ := fun i =>
      (Finset.range (j + 1)).sup (SchwartzMap.seminorm ℂ 0) (w.get i).2 / ε ^ K
    have hwt : ∀ i, 0 < wt i := fun i => div_pos (hpos i) (pow_pos hε0 K)
    have hmom := hsched N_n X href hX wt hwt start hsmall Y Finset.univ lvl hlvl
    simp only [Finset.card_univ, Fintype.card_fin] at hmom
    have hfac_pos : (0 : ℝ) < (w.length.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_pos w.length
    have hbf : (bell w.length : ℝ) / (w.length.factorial : ℝ) ≤ 1 := by
      rw [div_le_one hfac_pos]
      exact_mod_cast bell_le_factorial w.length
    have h1 : ‖T m w‖ ≤ (Bpref / (w.length.factorial : ℝ)) *
        ((bell w.length : ℝ) * C_sched ^ w.length *
          A.M lvl ^ (A.e Finset.univ + ε_loss) * ∏ i : Fin w.length, wt i) := by
      rw [heq]
      exact (norm_cumulantSum_le (Y.G lvl) (Bpref / (w.length.factorial : ℝ)) f hbound).trans
        (mul_le_mul_of_nonneg_left hmom (div_nonneg hBpref hfac_pos.le))
    have hprod_le :
        (C_sched * C_m) ^ w.length * ∏ i : Fin w.length, wt i ≤
        (w.map fun e => C₁ / ε ^ K * (Finset.range (j + 1)).sup (SchwartzMap.seminorm ℂ 0) e.2).prod := by
      rw [list_map_prod_eq_fin_prod]
      have hpow : (C_sched * C_m) ^ w.length = ∏ _i : Fin w.length, (C_sched * C_m) := by
        simp [Finset.prod_const]
      rw [hpow, ← Finset.prod_mul_distrib]
      refine Finset.prod_le_prod
        (fun i _ => mul_nonneg (mul_nonneg (zero_le_one.trans hCs) hCm) (hwt i).le)
        fun i _ => ?_
      have hsup_nn := word_sup_nonneg j (w.get i)
      dsimp only [wt]
      have := mul_le_mul_of_nonneg_right hCmul (div_nonneg hsup_nn (pow_nonneg hε0.le K))
      simpa only [mul_div_assoc', div_mul_eq_mul_div] using this
    have hrest_nn : 0 ≤ (Bpref * A.M lvl ^ (A.e Finset.univ + ε_loss)) *
        (C_sched ^ w.length * ∏ i : Fin w.length, wt i) :=
      mul_nonneg
        (mul_nonneg hBpref (Real.rpow_pos_of_pos (schedule_pos_M A _hA lvl) _).le)
        (mul_nonneg (pow_nonneg (zero_le_one.trans hCs) _) (Finset.prod_nonneg fun i _ => (hwt i).le))
    calc
      ‖T m w‖
          ≤ ((bell w.length : ℝ) / (w.length.factorial : ℝ)) *
              ((Bpref * A.M lvl ^ (A.e Finset.univ + ε_loss)) *
                (C_sched ^ w.length * ∏ i : Fin w.length, wt i)) :=
            h1.trans_eq (by ring)
      _ ≤ 1 * ((Bpref * A.M lvl ^ (A.e Finset.univ + ε_loss)) *
                (C_sched ^ w.length * ∏ i : Fin w.length, wt i)) :=
            mul_le_mul_of_nonneg_right hbf hrest_nn
      _ = (Bpref * A.M lvl ^ (A.e Finset.univ + ε_loss)) *
            (C_sched ^ w.length * ∏ i : Fin w.length, wt i) := one_mul _
      _ ≤ (Real.exp (C₀ * p m ^ 4) * C_m ^ w.length) *
            (C_sched ^ w.length * ∏ i : Fin w.length, wt i) :=
            mul_le_mul_of_nonneg_right hMbound
              (mul_nonneg (pow_nonneg (zero_le_one.trans hCs) _)
                (Finset.prod_nonneg fun i _ => (hwt i).le))
      _ = Real.exp (C₀ * p m ^ 4) * ((C_sched * C_m) ^ w.length * ∏ i : Fin w.length, wt i) := by
            rw [mul_pow]; ring
      _ ≤ Real.exp (C₀ * p m ^ 4) *
            (w.map fun e => C₁ / ε ^ K * (Finset.range (j + 1)).sup (SchwartzMap.seminorm ℂ 0) e.2).prod :=
            mul_le_mul_of_nonneg_left hprod_le (Real.exp_pos _).le
  · push Not at hpos
    obtain ⟨i₀, hi₀⟩ := hpos
    have hsup0 : (Finset.range (j + 1)).sup (SchwartzMap.seminorm ℂ 0) (w.get i₀).2 = 0 :=
      le_antisymm hi₀ (word_sup_nonneg j (w.get i₀))
    have h0 : SchwartzMap.seminorm ℂ 0 0 (w.get i₀).2 = 0 := by
      have hle : SchwartzMap.seminorm ℂ 0 0 (w.get i₀).2 ≤
          (Finset.range (j + 1)).sup (SchwartzMap.seminorm ℂ 0) (w.get i₀).2 :=
        Seminorm.le_def.mp
          (Finset.le_sup (f := SchwartzMap.seminorm ℂ 0) (Finset.mem_range.mpr (Nat.zero_lt_succ j)))
          (w.get i₀).2
      exact le_antisymm (hle.trans_eq hsup0) (apply_nonneg _ _)
    have he0 : (w.get i₀).2 = 0 := by
      ext x
      have hx : ‖(w.get i₀).2 x‖ ≤ SchwartzMap.seminorm ℂ 0 0 (w.get i₀).2 := by
        simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero] using
          SchwartzMap.le_seminorm ℂ 0 0 (w.get i₀).2 x
      rw [h0] at hx
      simpa using norm_le_zero_iff.mp hx
    rw [hzero ⟨w.get i₀, List.get_mem w i₀, he0⟩, norm_zero]
    exact hRHS_nn

/-- **Exact `TargetBareTransport.many p T` from `TargetSourceMoments` under an explicit
geometric-in-length moment bound** (replacing `bell w.length` by `C_m ^ w.length`, e.g., when a
cluster/tree decay bound absorbs the partition sum). -/
theorem many_of_sourceRecursion_compensated {V : Type} {p : ℕ → ℝ} {T : ℕ → Word V → ℂ}
    (h : ∀ Aset : Finset V,
      ∃ (C₀ C₁ : ℝ) (K j : ℕ), 0 ≤ C₁ ∧
        ∀ᶠ m in atTop, ∀ (ε : ℝ) (w : Word V),
          0 < ε → ε ≤ 1 → (∀ e ∈ w, e.1 ∈ Aset) → Apart (p m) ε w →
          (∀ e ∈ w, ∀ x ∈ tsupport e.2, ∀ μ, |x μ| ≤ p m / 2) →
            ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (I : Finset ι)
              (G : Finset ι → ℂ) (Bpref C_m : ℝ),
              0 ≤ Bpref ∧ 0 ≤ C_m ∧
              Bpref * C_m ^ w.length ≤ Real.exp (C₀ * p m ^ 4) * C₁ ^ w.length ∧
              ((∃ (f : Finpartition I → ℂ),
                T m w = ∑ π : Finpartition I, f π ∧
                (∀ π, ‖f π‖ ≤ Bpref * ∏ J ∈ π.parts, ‖G J‖) ∧
                normFullMoment G I ≤
                  C_m ^ w.length *
                    (w.map fun e => (1 / ε ^ K) * (Finset.range (j + 1)).sup (SchwartzMap.seminorm ℂ 0) e.2).prod) ∨
              ‖T m w‖ ≤
                Bpref *
                  (C_m ^ w.length *
                    (w.map fun e => (1 / ε ^ K) * (Finset.range (j + 1)).sup (SchwartzMap.seminorm ℂ 0) e.2).prod))) :
    many p T := by
  refine many_of_split_const fun Aset => ?_
  obtain ⟨C₀, C₁, K, j, hC₁, hev⟩ := h Aset
  refine ⟨C₀, C₁, K, j, hC₁, hev.mono ?_⟩
  intro m hm ε w hε0 hε1 hA hap hbox
  obtain ⟨ι, hfin, hdec, I, G, Bpref, C_m, hBpref, hCm, hcomp, hcase⟩ := hm ε w hε0 hε1 hA hap hbox
  letI := hfin
  letI := hdec
  let P : ℝ :=
    (w.map fun e => (1 / ε ^ K) * (Finset.range (j + 1)).sup (SchwartzMap.seminorm ℂ 0) e.2).prod
  have hP_nn : 0 ≤ P :=
    List.prod_nonneg fun y hy => by
      obtain ⟨e', _, rfl⟩ := List.mem_map.mp hy
      exact mul_nonneg (div_nonneg zero_le_one (pow_nonneg hε0.le K)) (word_sup_nonneg j e')
  have hle : ‖T m w‖ ≤ Bpref * (C_m ^ w.length * P) := by
    rcases hcase with ⟨f, heq, hf, hmom⟩ | hdir
    · rw [heq]
      exact (norm_cumulantSum_le G Bpref f hf).trans (mul_le_mul_of_nonneg_left hmom hBpref)
    · exact hdir
  have hpowP : C₁ ^ w.length * P =
      (w.map fun e => (C₁ / ε ^ K) * (Finset.range (j + 1)).sup (SchwartzMap.seminorm ℂ 0) e.2).prod := by
    dsimp only [P]
    rw [list_map_prod_eq_fin_prod, list_map_prod_eq_fin_prod]
    have hpow : C₁ ^ w.length = ∏ _i : Fin w.length, C₁ := by simp [Finset.prod_const]
    rw [hpow, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by ring
  calc
    ‖T m w‖ ≤ (Bpref * C_m ^ w.length) * P := hle.trans_eq (by ring)
    _ ≤ (Real.exp (C₀ * p m ^ 4) * C₁ ^ w.length) * P :=
          mul_le_mul_of_nonneg_right hcomp hP_nn
    _ = Real.exp (C₀ * p m ^ 4) * (C₁ ^ w.length * P) := mul_assoc _ _ _
    _ = Real.exp (C₀ * p m ^ 4) *
          (w.map fun e => (C₁ / ε ^ K) * (Finset.range (j + 1)).sup (SchwartzMap.seminorm ℂ 0) e.2).prod := by
          rw [hpowP]

/-- **Direct call to `TargetSourceMoments.fullMoment_bound_sourceRecursion_weighted` at fixed word
length `k` and fixed admissible schedule `A`.** Produces a single constant `C ≥ 0` independent of
`m, ε, w, N_n, X, start, Y, lvl`, exposing the exact `(bell k : ℝ)` factor. -/
theorem sourceRecursion_fixed_length_bound {V : Type} (k : ℕ)
    (A : Schedule (Fin k)) (hA : A.Admissible)
    (ε_loss : ℝ) (hε0 : 0 < ε_loss) (hε1 : ε_loss ≤ 1 / 10) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (lvl N_n : ℕ) (X : Maps.{u} (Fin k)),
        (∀ J : Finset (Fin k), J.Nonempty → A.r J ≤ N_n) → lvl ≤ N_n → X.Bounded A N_n →
        ∀ (K j : ℕ) (ε : ℝ) (w : Word V) (hwlen : w.length = k), 0 < ε →
        (∀ i : Fin k, 0 < (Finset.range (j + 1)).sup (SchwartzMap.seminorm ℂ 0)
          (w.get (i.cast hwlen.symm)).2) →
        let wt : Fin k → ℝ := fun i =>
          (Finset.range (j + 1)).sup (SchwartzMap.seminorm ℂ 0)
            (w.get (i.cast hwlen.symm)).2 / ε ^ K
        ∀ (start : ∀ J : Finset (Fin k), X.V (A.r J) J),
          (∀ J : Finset (Fin k), J.Nonempty → ‖start J‖ ≤ A.c₀ * ∏ i ∈ J, wt i) →
        ∀ (Y : X.Solution A N_n start) (Bpref : ℝ), 0 ≤ Bpref →
        ∀ (z : ℂ) (f : Finpartition (Finset.univ : Finset (Fin k)) → ℂ),
          z = ∑ π : Finpartition (Finset.univ : Finset (Fin k)), f π →
          (∀ π, ‖f π‖ ≤ Bpref * ∏ J ∈ π.parts, ‖Y.G lvl J‖) →
          ‖z‖ ≤ Bpref * ((bell k : ℝ) * (max 1 C) ^ k *
            A.M lvl ^ (A.e Finset.univ + ε_loss) *
            (w.map fun e => (1 / ε ^ K) * (Finset.range (j + 1)).sup (SchwartzMap.seminorm ℂ 0) e.2).prod) := by
  obtain ⟨C, hC, hmom⟩ := fullMoment_bound_sourceRecursion_weighted.{u} (Fin k) A hA ε_loss hε0 hε1
  refine ⟨C, hC, ?_⟩
  intro lvl N_n X href hlvl hX K j ε w hwlen hε hpos wt start hsmall Y Bpref hBpref z f heq hbound
  have hwt : ∀ i : Fin k, 0 < wt i := fun i => div_pos (hpos i) (pow_pos hε K)
  have hm := hmom N_n X href hX wt hwt start hsmall Y Finset.univ lvl hlvl
  simp only [Finset.card_univ, Fintype.card_fin] at hm
  have hprod_eq : ∏ i : Fin k, wt i =
      (w.map fun e => (1 / ε ^ K) * (Finset.range (j + 1)).sup (SchwartzMap.seminorm ℂ 0) e.2).prod := by
    subst hwlen
    rw [list_map_prod_eq_fin_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    dsimp only [wt]
    simp only [Fin.cast_refl, id_eq]
    ring
  rw [hprod_eq] at hm
  rw [heq]
  exact (norm_cumulantSum_le (Y.G lvl) Bpref f hbound).trans
    (mul_le_mul_of_nonneg_left hm hBpref)

/-! ## 5. Direct bridges into `OneArray.many`, `RawArray.Laws.many`, and `RawArray.Bounded` -/

/-- Direct bridge from `TargetBareTransport.many` on bare limits + `bareBound` + `marked`
into the exact `OneArray.many` field type, `RawArray.Bounded`, and `NullReference`. -/
theorem many_and_bounded_of_bare
    {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}
    {mix : ℕ → ℕ → Bare →ₗ[ℂ] Bare} {c : SU2 → ℝ} {β : ℕ → ℕ → ℝ}
    {ref : (Field → ℂ) →ₗ[ℂ] Bare}
    (hc : IsCutoff c) (b : bareBound p N c β mix) (s : marked p N c β Z mix ref)
    (bmany : ∀ φ T, StrictMono φ → bareLimit p N c β mix φ T → many p T) :
    (∀ (X : RawArray p N Z) ι, IsBare X mix ι → ∀ φ S, StrictMono φ → X.CutoffLimit c β φ S →
      ∀ A : Finset X.R, ∃ (C : ℝ) (K j : ℕ), ∀ᶠ m in atTop, ∀ (ε : ℝ) (w : Word X.R),
        0 < ε → ε ≤ 1 → (∀ e ∈ w, e.1 ∈ A) → Apart (p m) ε w →
        (∀ e ∈ w, ∀ x ∈ tsupport e.2, ∀ μ, |x μ| ≤ p m / 2) →
          ‖S m w‖ ≤ Real.exp (C * p m ^ 4) *
            (w.map fun e => C / ε ^ K * (Finset.range (j + 1)).sup (SchwartzMap.seminorm ℂ 0) e.2).prod) ∧
    (∀ (X : RawArray p N Z) ι, IsBare X mix ι → X.Bounded c β) ∧
    (∀ (X : RawArray p N Z) ι, IsBare X mix ι → NullReference X ι c β ref) :=
  ⟨fun _ _ k => (bare_many_iff k hc s).mpr bmany,
   fun _ _ k => bounded_of_marked k hc b s,
   fun _ _ k => null_of_slots ((marked_iff k).mp s)⟩

/-- End-to-end bridge producing exact `OneArray.many` from uniform finite-cutoff per-insertion
chessboard bounds on `bareValue` plus `marked`. -/
theorem oneArray_many_of_bareLimit_chessboard
    {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}
    {mix : ℕ → ℕ → Bare →ₗ[ℂ] Bare} {c : SU2 → ℝ} {β : ℕ → ℕ → ℝ}
    {ref : (Field → ℂ) →ₗ[ℂ] Bare}
    (hc : IsCutoff c) (s : marked p N c β Z mix ref)
    (h : ∀ A : Finset Bare, ∃ (C₀ B : ℝ) (K j : ℕ), 0 ≤ B ∧
      ∀ᶠ m in atTop, ∀ (ε : ℝ) (w : Word Bare),
        0 < ε → ε ≤ 1 → (∀ e ∈ w, e.1 ∈ A) → Apart (p m) ε w →
        (∀ e ∈ w, ∀ x ∈ tsupport e.2, ∀ μ, |x μ| ≤ p m / 2) →
          ∀ᶠ n in atTop,
            ‖bareValue (p m) (β m n) c (N m n) (mix m n) w‖ ≤
              Real.exp (C₀ * p m ^ 4) *
                (w.map fun e => (B / ε ^ K) * (Finset.range (j + 1)).sup (SchwartzMap.seminorm ℂ 0) e.2).prod) :
    ∀ (X : RawArray p N Z) ι, IsBare X mix ι → ∀ φ S, StrictMono φ → X.CutoffLimit c β φ S →
      ∀ A : Finset X.R, ∃ (C : ℝ) (K j : ℕ), ∀ᶠ m in atTop, ∀ (ε : ℝ) (w : Word X.R),
        0 < ε → ε ≤ 1 → (∀ e ∈ w, e.1 ∈ A) → Apart (p m) ε w →
        (∀ e ∈ w, ∀ x ∈ tsupport e.2, ∀ μ, |x μ| ≤ p m / 2) →
          ‖S m w‖ ≤ Real.exp (C * p m ^ 4) *
            (w.map fun e => C / ε ^ K * (Finset.range (j + 1)).sup (SchwartzMap.seminorm ℂ 0) e.2).prod := by
  intro X ι k
  refine (bare_many_iff k hc s).mpr fun φ T hφ hlim => ?_
  refine many_of_bareLimit_chessboard hlim fun A => ?_
  obtain ⟨C₀, B, K, j, hB, hev⟩ := h A
  exact ⟨C₀, B, K, j, hB, hev.mono fun m hm ε w hε0 hε1 hA hap hbox =>
    hφ.tendsto_atTop.eventually (hm ε w hε0 hε1 hA hap hbox)⟩

/-- End-to-end bridge producing exact `OneArray.many` from uniform finite-cutoff
`TargetReconstruction.Cells.Realization` witnesses on `bareValue` plus `marked`. -/
theorem oneArray_many_of_bareLimit_realizations
    {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}
    {mix : ℕ → ℕ → Bare →ₗ[ℂ] Bare} {c : SU2 → ℝ} {β : ℕ → ℕ → ℝ}
    {ref : (Field → ℂ) →ₗ[ℂ] Bare}
    (hc : IsCutoff c) (s : marked p N c β Z mix ref)
    (h : ∀ A : Finset Bare, ∃ (C₀ C E B₀ : ℝ) (K j : ℕ),
      0 ≤ C ∧ 1 ≤ E * C ∧ 0 ≤ B₀ ∧
      ∀ᶠ m in atTop, ∀ (ε : ℝ) (w : Word Bare),
        0 < ε → ε ≤ 1 → (∀ e ∈ w, e.1 ∈ A) → Apart (p m) ε w →
        (∀ e ∈ w, ∀ x ∈ tsupport e.2, ∀ μ, |x μ| ≤ p m / 2) →
          ∀ᶠ n in atTop,
            ∃ z : ℂ,
              ‖bareValue (p m) (β m n) c (N m n) (mix m n) w‖ ≤
                Real.exp (C₀ * p m ^ 4) * ‖z‖ ∧
              Nonempty (Realization
                (fun i : Fin w.length =>
                  (B₀ / ε ^ K) * (Finset.range (j + 1)).sup (SchwartzMap.seminorm ℂ 0) (w.get i).2)
                C E z)) :
    ∀ (X : RawArray p N Z) ι, IsBare X mix ι → ∀ φ S, StrictMono φ → X.CutoffLimit c β φ S →
      ∀ A : Finset X.R, ∃ (C : ℝ) (K j : ℕ), ∀ᶠ m in atTop, ∀ (ε : ℝ) (w : Word X.R),
        0 < ε → ε ≤ 1 → (∀ e ∈ w, e.1 ∈ A) → Apart (p m) ε w →
        (∀ e ∈ w, ∀ x ∈ tsupport e.2, ∀ μ, |x μ| ≤ p m / 2) →
          ‖S m w‖ ≤ Real.exp (C * p m ^ 4) *
            (w.map fun e => C / ε ^ K * (Finset.range (j + 1)).sup (SchwartzMap.seminorm ℂ 0) e.2).prod := by
  intro X ι k
  refine (bare_many_iff k hc s).mpr fun φ T hφ hlim => ?_
  refine many_of_bareLimit_realizations hlim fun A => ?_
  obtain ⟨C₀, C, E, B₀, K, j, hC, hEC, hB₀, hev⟩ := h A
  exact ⟨C₀, C, E, B₀, K, j, hC, hEC, hB₀, hev.mono fun m hm ε w hε0 hε1 hA hap hbox =>
    hφ.tendsto_atTop.eventually (hm ε w hε0 hε1 hA hap hbox)⟩

end TargetManyComparison
