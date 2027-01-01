import Su2Mass.Minors

/-! On the active integration region the affine mass interpolation is a contraction. The slope of the full charged matrix has norm at most two. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 480000
set_option maxRecDepth 4400

variable {k d n : ℕ} {r : FixedRegulator} {m t u : ℝ}

variable [NeZero n] {U : Config n} {β : ℝ}

theorem majorana_contraction (ha : gaugeDensity β U ≠ 0) (hm : 0 ≤ m) (hu : m ≤ 1) :
    ‖majoranaMatrix U m‖ ≤ 1 := by
  rw [majoranaMatrix]
  refine (norm_mul_le _ _).trans ?_
  rw [charge_norm,one_mul,massive]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,norm_one,mul_one,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hm,abs_of_nonneg (sub_nonneg.mpr hu)]
  have h := mul_le_of_le_one_right (sub_nonneg.mpr hu) (overlap_contraction β U ha)
  linarith

theorem majorana_change (ha : gaugeDensity β U ≠ 0) (m t : ℝ) :
    ‖majoranaMatrix U m - majoranaMatrix U t‖ ≤ 2*|m-t| := by
  have he : massive U m - massive U t = ((m-t:ℝ):ℂ) • (1-overlap U) := by
    simp only [massive,Complex.ofReal_sub,Complex.ofReal_one,smul_sub,sub_smul,one_smul]
    abel
  rw [majoranaMatrix,majoranaMatrix,← mul_sub,he]
  refine (norm_mul_le _ _).trans ?_
  rw [charge_norm,one_mul,norm_smul,Complex.norm_real,Real.norm_eq_abs,mul_comm]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  refine (norm_sub_le _ _).trans ?_
  rw [norm_one]
  linarith [overlap_contraction β U ha]

theorem field_change (ha : gaugeDensity β U ≠ 0) (hm : m ∈ Set.Icc (0:ℝ) 1)
    (ht : t ∈ Set.Icc (0:ℝ) 1)
    {f : Fin k → Slot n → ℂ} {L : Fin k → ℝ} (hf : ∀ j i, ‖f j i‖ ≤ L j) :
    ‖fieldWord U m k f‖ ≤ ((slotCount n).factorial:ℝ) * ∏ j, L j ∧
    ‖fieldWord U m k f - fieldWord U t k f‖ ≤ ((slotCount n).factorial:ℝ) *
      ((∏ j, L j) * ((slotCount n:ℝ)*|m-t|)) := by
  have h (u : ℝ) (hu : u ∈ Set.Icc (0:ℝ) 1) :
      ∀ i j, ‖orderedMatrix (majoranaMatrix U u) i j‖ ≤ 1 :=
    fun _ _ => (entry_bound _ _ _).trans (majorana_contraction ha hu.1 hu.2)
  have he : ∀ i j, ‖orderedMatrix (majoranaMatrix U m) i j -
      orderedMatrix (majoranaMatrix U t) i j‖ ≤ 2*|m-t| :=
    fun _ _ => (entry_bound (majoranaMatrix U m - majoranaMatrix U t) _ _).trans
      (majorana_change ha m t)
  unfold fieldWord
  exact ⟨raw_bound (h m hm) (fun i _ => hf i _),
    raw_difference (h m hm) (h t ht) he (abs_nonneg _) (fun i _ => hf i _)⟩

end XuGap.Su2Construction
end
