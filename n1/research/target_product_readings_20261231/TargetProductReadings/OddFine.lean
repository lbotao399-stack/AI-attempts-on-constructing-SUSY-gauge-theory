import TargetProductReadings.EuclideanSign
import TargetProductReadings.FieldSign
import TargetProductReadings.FieldMoves

/-! Every odd product vanishes already at each fine configuration after Berezin integration. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

open Paper

variable {N : ℕ+} {c : SU2 → ℝ} {k : ℕ}

theorem flip_word (r : Regulator) (l : Fin k → Paper.Field) (f : Fin k → Space → ℂ)
    (U : GaugeField (r.size*2)) :
    flipGrass r.size (insertions (N := r.size) r.mesh r.Z l f U) =
      wordSign l • insertions (N := r.size) r.mesh r.Z l f U := by
  unfold insertions
  rw [map_list_prod,List.map_ofFn]
  simp only [Function.comp_def,flip_smear r.blocks]
  exact scalar_slots _ _

theorem odd_top (M : FieldOp N) {x : Grassmann N} {w : ℂ} (hw : w ≠ 1)
    (h : flipGrass N x = w • x) : berezin (gaussian M * x) = 0 := by
  apply sign_forces_zero hw
  have he := flip_top (gaussian M * x)
  rwa [map_mul,flip_gaussian,h,mul_smul_comm,map_smul,smul_eq_mul] at he

theorem odd_physical (r : Regulator) (c : SU2 → ℝ) (l : Fin k → Paper.Field)
    (hw : wordSign l ≠ 1) (f : Fin k → Space → ℂ) : physicalWord r c l f = 0 := by
  have h0 : latticeIntegral (N := r.size) r.beta c
      (insertions r.mesh r.Z l (covered (lengthOf r) l f)) = 0 := by
    unfold latticeIntegral
    have he (U : GaugeField (r.size*2)) := odd_top
      (onSpin chargeConj * overlap (opposite r.size) (fermionLinks U)) hw
      (flip_word r l (covered (lengthOf r) l f) U)
    refine (integral_congr_ae (g := fun _ => (0 : ℂ)) (Eventually.of_forall fun U => ?_)).trans
      (integral_zero _ _)
    exact (congrArg (fun z => (wilsonWeight r.beta c U : ℂ) * z) (he U)).trans (mul_zero _)
  exact (congrArg (fun z => z / _) h0).trans (zero_div _)

end
end TargetReconstruction.UniformOrder
