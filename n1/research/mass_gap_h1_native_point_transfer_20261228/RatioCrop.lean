import D4Bridge.SliceMean
import XuGap.ActualBoostedCropInput
import XuGap.BoostEnergy

/-! For a boost of parameter τ, choose any larger band d containing the image of the low input band. The transverse widths only depend on the original energy L. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open Real
open scoped ComplexConjugate
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {Λ : Type} [Group Λ] [TopologicalSpace Λ] {S : JointSpectrum H}
    {A : LorentzAction S Λ} {τ L d E b s R : ℝ} {e : GapScale}
    (P : AdaptedBoost A τ)
theorem ratio_crop_symbol (ht : 0 < τ) (ht' : τ ≤ 1) (hd : 0 ≤ d) (hi : L/τ ≤ d)
    (p : FourMomentum) (hp : ‖p.2‖ ≤ p.1) (hc : p.1 ≤ L) :
    actualTransverseCropSymbol d hd (-L) L (-L) L (A.momentum P.g p) = 1 := by
  have h₁ : (A.momentum P.g p).1 ≤ d := by
    refine (P.energy ht ht' p hp).trans ?_
    rw [one_div,inv_mul_eq_div]
    exact (div_le_div_of_nonneg_right hc ht.le).trans hi
  have h₂ : ‖(splitPosition (P.axes (jointVector p))).2‖ ≤ L := by
    rw [P.spatial,split_joint]
    exact hp.trans hc
  have h₃ (i : Fin 3) : |(splitPosition (P.axes (jointVector p))).2 i| ≤ L :=
    (PiLp.norm_apply_le _ _).trans h₂
  apply actualTransverseCrop_one _ _ _ _ _ _ _ (A.cone _ p hp) h₁
  all_goals
    have hm := P.map (jointVector p)
    rw [split_joint] at hm
    rw [hm]
  · exact (abs_le.mp (h₃ 0)).1
  · exact (abs_le.mp (h₃ 0)).2
  · exact (abs_le.mp (h₃ 1)).1
  · exact (abs_le.mp (h₃ 1)).2

theorem ratio_crop_input (ht : 0 < τ) (ht' : τ ≤ 1) (hd : 0 ≤ d) (hi : L/τ ≤ d)
    (v : H) :
    S.read (actualTransverseCropSymbol d hd (-L) L (-L) L)
        ((A.motion P.g).W (S.cut L v)) = (A.motion P.g).W (S.cut L v) := by
  let f := actualTransverseCropSymbol d hd (-L) L (-L) L
  have hf : BoundedSymbol f := actualTransverseCrop_bounded _ _ _ _ _ _
  rw [(A.motion P.g).implement f hf]
  congr 1
  change S.read (f ∘ A.momentum P.g) (S.read (energySymbol L) v) = S.read (energySymbol L) v
  have hg : BoundedSymbol (f ∘ A.momentum P.g) :=
    ⟨hf.1.comp (A.motion P.g).continuous.measurable,⟨hf.2.choose,fun p => hf.2.choose_spec _⟩⟩
  rw [← ContinuousLinearMap.mul_apply,← S.mul hg (energySymbol_bounded _)]
  refine DFunLike.congr_fun (S.congr (hg.product (energySymbol_bounded _))
    (energySymbol_bounded _) ?_) v
  intro p hp
  change (f ∘ A.momentum P.g) p * energySymbol L p = energySymbol L p
  by_cases h : p.1 ≤ L
  · rw [energySymbol,if_pos h,mul_one]
    exact ratio_crop_symbol P ht ht' hd hi p hp h
  · simp [energySymbol,h]

theorem ratio_band_input (ht : 0 < τ) (ht' : τ ≤ 1) (hd : 0 ≤ d) (hi : L/τ ≤ d)
    (v : H) :
    S.cut d ((A.motion P.g).W (S.cut L v)) = (A.motion P.g).W (S.cut L v) := by
  have h := ratio_crop_input P ht ht' hd hi v
  refine (congrArg (S.cut d) h.symm).trans ?_
  rw [← ContinuousLinearMap.mul_apply,actualTransverseCrop_inside,h]

#print axioms XuGap.NativeSchwartz.ratio_crop_symbol
#print axioms XuGap.NativeSchwartz.ratio_crop_input
#print axioms XuGap.NativeSchwartz.ratio_band_input
end XuGap.NativeSchwartz
