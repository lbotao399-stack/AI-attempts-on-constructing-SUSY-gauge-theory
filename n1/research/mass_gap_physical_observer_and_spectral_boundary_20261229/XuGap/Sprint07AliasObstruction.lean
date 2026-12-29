import XuGap.Sprint07ActualWindow

/-!
An obstruction in terms of the observed eigenvectors alone. A family of
high vectors may be collinear with one low output modulo the entire
threshold image, including a singular or redundant threshold block.
-/
noncomputable section
namespace XuGap.Sprint07.Actual
open XuGap.ActualFiniteSU2OverlapU01
open scoped InnerProductSpace

variable {n : ℕ} [NeZero n] (U : Config n) {Y : Type*}
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [FiniteDimensional ℂ Y]
  (B : Fine n →ₗ[ℂ] Y) (q τ : ℝ)

/-- The threshold vectors may be indexed with multiplicity and the set
may be empty. All aliases use the same physical B. -/
theorem alias_budget (h : HiddenGap U B q τ)
    (l : Slot n) (hl : q ≤ energy U l) (hlt : energy U l < τ)
    (s t : Finset (Slot n)) (hs : ∀ i ∈ s, τ < energy U i)
    (ht : ∀ j ∈ t, energy U j = τ)
    (c : Slot n → ℂ) (d : Slot n → Slot n → ℂ)
    (ha : ∀ i ∈ s, B (basis U i) =
      c i • B (basis U l) + ∑ j ∈ t, d i j • B (basis U j)) :
    ∑ i ∈ s, ‖c i‖^2 * (τ - energy U l) / (energy U i - τ) ≤ 1 := by
  let w : Fine n := EuclideanSpace.single l 1
  let e := activeEnergy (energy U) q τ
  obtain ⟨Z, hZ⟩ := simultaneous_shells U B q τ h
  let y := Z w
  let z := observed U B q y
  have hw : Matches (basis U) e τ τ w z := (hZ w).1
  have hm : mass (basis U) e τ τ z ≤ 1 := by
    simpa [w, EuclideanSpace.norm_single] using (hZ w).2.1
  have he (i : Slot n) (hi : q ≤ energy U i) : e i = energy U i := if_pos hi
  have low : ⟪B (basis U l), y⟫_ℂ = (Real.sqrt (τ - energy U l) : ℂ) := by
    have eqn := hw l (by rw [he l hl]; exact hlt.le)
    rw [show z = observed U B q y from rfl, projected_coefficient, if_pos hl,
      loss, he l hl] at eqn
    simpa [w, EuclideanSpace.single_apply] using eqn
  have neutral (j) (hj : j ∈ t) : ⟪B (basis U j), y⟫_ℂ = 0 := by
    have hq : q ≤ energy U j := by rw [ht j hj]; exact hl.trans hlt.le
    have eqn := hw j (by rw [he j hq, ht j hj])
    rw [show z = observed U B q y from rfl, projected_coefficient, if_pos hq,
      loss, he j hq, ht j hj] at eqn
    simpa using eqn
  apply le_trans _ hm
  unfold mass
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) ?_)
  · apply Finset.sum_le_sum
    intro i hi
    have hq := hl.trans (hlt.trans (hs i hi)).le
    have hzero : ⟪∑ j ∈ t, d i j • B (basis U j), y⟫_ℂ = 0 := by
      rw [sum_inner]
      exact Finset.sum_eq_zero (fun j hj => by rw [inner_smul_left, neutral j hj, mul_zero])
    rw [he i hq, if_pos (hs i hi), show z = observed U B q y from rfl,
      projected_coefficient, if_pos hq, ha i hi, inner_add_left, hzero, add_zero,
      inner_smul_left, low, norm_mul, RCLike.norm_conj, Complex.norm_real,
      Real.norm_eq_abs, mul_pow, sq_abs, Real.sq_sqrt (sub_nonneg.mpr hlt.le)]
  · intro i _ _
    split
    next hi => exact div_nonneg (sq_nonneg _) (sub_nonneg.mpr hi.le)
    next => exact le_rfl

/-- A strict budget violation produces a hidden regular vector of negative
excess for the actual overlap, even with other low modes present. -/
theorem alias_witness (l : Slot n) (hl : q ≤ energy U l) (hlt : energy U l < τ)
    (s t : Finset (Slot n)) (hs : ∀ i ∈ s, τ < energy U i)
    (ht : ∀ j ∈ t, energy U j = τ)
    (c : Slot n → ℂ) (d : Slot n → Slot n → ℂ)
    (ha : ∀ i ∈ s, B (basis U i) =
      c i • B (basis U l) + ∑ j ∈ t, d i j • B (basis U j))
    (hover : 1 < ∑ i ∈ s, ‖c i‖^2 * (τ - energy U l) / (energy U i - τ)) :
    ∃ u, mask U q u = u ∧ normalized B u = 0 ∧ ‖dirac U u‖^2 < τ * ‖u‖^2 := by
  have h : ¬ HiddenGap U B q τ := fun h =>
    (not_lt.mpr (alias_budget U B q τ h l hl hlt s t hs ht c d ha)) hover
  unfold HiddenGap at h
  push_neg at h
  exact h

end XuGap.Sprint07.Actual

#print axioms XuGap.Sprint07.Actual.alias_budget
#print axioms XuGap.Sprint07.Actual.alias_witness
