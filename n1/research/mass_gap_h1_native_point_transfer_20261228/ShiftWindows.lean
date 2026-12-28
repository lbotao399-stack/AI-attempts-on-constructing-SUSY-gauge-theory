import D4Bridge.RowParity

/-! Translate the rows before passing to the ultralimit. The time windows
are unchanged by spatial or temporal translations, even when the
translation vector varies with the index. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open ActualUltraPreHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {S : JointSpectrum H}

    (e : ℕ → ℝ)
    (U : Ultrafilter ℕ) (he : ∀ i, 0 < e i)
    (F : ℕ → Module.End ℂ S.resolution.smooth) (R : OriginalRowModel S e he F)

theorem raw_row : ActualRawEq13 S e F R.degree := by
  intro N
  obtain ⟨C,hC,h⟩ := R.rows N
  refine ⟨C,hC,fun i j k v => ?_⟩
  rw [← actualOriginalRawWindow_native S e he F R.bounds j k i v]
  exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (h j k i) (norm_nonneg _))

theorem window_move {r : ℝ} (hr : 0 < r) (j : ℕ) (x : Momentum) (v : H) :
    actualEnergyWindow S r j (S.move x v) = S.move x (actualEnergyWindow S r j v) := by
  have aux (d : ℝ) : S.cut d (S.move x v) = S.move x (S.cut d v) :=
    DFunLike.congr_fun (S.U_cut (splitPosition x) d).eq.symm v
  rw [actualEnergyWindow_eq S r hr.le]
  split <;> simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.zero_apply,
    map_sub,map_zero,aux]

theorem window_core_move (r : ℝ) (k : ℕ) (x : Momentum) (v : H) :
    S.translate x (actualRawWindowCore S r k v) = actualRawWindowCore S r k (S.move x v) := by
  apply Subtype.ext
  have aux (d : ℝ) : S.move x (originalSmoothCut S d v) =
      (originalSmoothCut S d (S.move x v) : H) :=
    DFunLike.congr_fun (S.U_cut (splitPosition x) d).eq v
  change S.move x (actualRawWindowCore S r k v) = (actualRawWindowCore S r k (S.move x v) : H)
  unfold actualRawWindowCore
  split <;> simp only [LinearMap.sub_apply,LinearMap.zero_apply,
    Submodule.coe_sub,Submodule.coe_zero,map_sub,map_zero,aux]

theorem shifted_rows (x : ℕ → Momentum) :
    ActualRawEq13 S e (fun i => S.shiftCore (x i) (F i)) R.degree := by
  intro N
  obtain ⟨C,hC,h⟩ := raw_row e he F R N
  refine ⟨C,hC,fun i j k v => ?_⟩
  change ‖actualEnergyWindow S (e i) j
    (S.move (x i) (F i (S.translate (-(x i)) (actualRawWindowCore S (e i) k v))))‖ ≤ _
  rw [window_core_move,window_move (he i),JointSpectrum.move,S.unitary]
  have hd := h i j k (S.move (-(x i)) v)
  rwa [show ‖S.move (-(x i)) v‖ = ‖v‖ from S.unitary _ _] at hd

#print axioms XuGap.NativeSchwartz.raw_row
#print axioms XuGap.NativeSchwartz.window_move
#print axioms XuGap.NativeSchwartz.window_core_move
#print axioms XuGap.NativeSchwartz.shifted_rows
end XuGap.NativeSchwartz
