import Su2Weighted.Chart

/-! A change at a single original link affects at most two site rows of the Wilson matrix and at most one coarse row of the physical average. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Weighted
open XuGap.Su2Construction.Fine
open XuGap.Su2Construction.Block
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01
open ActualU1WilsonFrameU01 ActualU1AdmittedPolarityU01
open ActualU1BlockShiftU01 ActualU1PolaritySpectralU01
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

variable {n l : ℕ}

variable [NeZero n]

omit [NeZero n] in
theorem trace_rows (A : Matrix (Slot n) (Slot l) ℂ) (X : Finset (Site n)) {c r : ℝ}
    (hc : 1 ≤ c) (hs : ↑((fibers X).card) ≤ c) (ha : ‖A‖ ≤ r)
    (hz : ∀ i j, i.1 ∉ X → A i j = 0) : TraceBound A (c*r) := by
  have hr := (norm_nonneg _).trans ha
  refine ⟨ha.trans (le_mul_of_one_le_left hr hc),?_⟩
  intro T
  rw [Matrix.trace,← Finset.sum_subset (Finset.subset_univ (fibers X)) (by
    intro i _ hi
    have hn : i.1 ∉ X := mt in_fiber.mpr hi
    simp [Matrix.diag_apply,Matrix.mul_apply,hz i _ hn])]
  apply (norm_sum_le _ _).trans
  rw [mul_assoc]
  apply le_trans (b:=∑ _ ∈ fibers X, (r*‖T‖))
  · apply Finset.sum_le_sum
    intro i _
    exact (entry_bound (A*T) i i).trans ((Matrix.l2_opNorm_mul _ _).trans
      (mul_le_mul_of_nonneg_right ha (norm_nonneg _)))
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hs (by positivity)

def Except (e : Link n) (Z W : Links n) : Prop := ∀ d, d ≠ e → Z d = W d

omit [NeZero n] in
theorem avg_same {e : Link (n*3)} {Z W : Links (n*3)} (h : Except e Z W)
    (i : Slot n) (j : Slot (n*3))
    (hi : i.1 ≠ ((cells n).symm e.1).1) : avg Z i j = avg W i j := by
  rw [avg_at,avg_at]
  split
  next he =>
    have hb : branch Z j.1 = branch W j.1 := by
      unfold branch word
      congr 1
      apply List.map_congr_left
      intro d hd
      apply h
      rintro rfl
      exact hi (he.1.trans (route_cell _ _ _ hd).symm)
    rw [hb]
  rfl

omit [NeZero n] in
theorem spin_row (M : SpinM) (A B : Op n) (i j : Slot n)
    (h : ∀ k : Slot n, i.1 = k.1 → A k j = B k j) :
    (liftSpin (n:=n) M * A) i j = (liftSpin (n:=n) M * B) i j := by
  rw [Matrix.mul_apply,Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro k _
  by_cases he : i.1 = k.1
  · rw [h _ he]
  simp [liftSpin,he]

theorem wilson_same {e : Link n} {Z W : Links n} (h : Except e Z W)
    (i j : Slot n) (hi : i.1 ∉ ({e.1,advance e.1 e.2} : Finset (Site n))) :
    wilson Z i j = wilson W i j := by
  have hp (μ : Fin 4) (k : Slot n) (hk : i.1 = k.1) : hopLink Z μ k j = hopLink W μ k j := by
    have he : (k.1,μ) ≠ e := fun eq => hi (Finset.mem_insert.mpr
      (Or.inl (hk.trans (congrArg Prod.fst eq))))
    simp only [hopLink,blockShift,h _ he]
  have hr (μ : Fin 4) (k : Slot n) (hk : i.1 = k.1) : hopLink Z μ j k = hopLink W μ j k := by
    by_cases he : (j.1,μ) = e
    · have hv : k.1 ≠ advance j.1 μ := by
        intro he'
        apply hi
        rw [← he,hk,he']
        simp
      simp [hopLink,blockShift,advancePerm,hv]
    simp only [hopLink,blockShift,h _ he]
  unfold wilson kernel chir
  apply spin_row
  intro k hk
  simp only [Matrix.add_apply,Matrix.sum_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro μ _
  simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,Matrix.transpose_apply,
    hp _ _ hk,hr _ _ hk]
  congr 1
  apply spin_row
  intro a ha
  simp only [Matrix.smul_apply,Matrix.sub_apply,Matrix.transpose_apply,hp _ _ (hk.trans ha),
    hr _ _ (hk.trans ha)]

end XuGap.Su2Construction.Weighted
end
