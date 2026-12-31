import XuGap.MomentumMesh

/-!
# Lebesgue measure under the time-space split and physical dilation
-/

noncomputable section

open Filter Topology Set

open scoped ContDiff ENat

namespace XuGap

open MeasureTheory

def positionEquiv : Momentum ≃ᵐ FourMomentum :=
  (MeasurableEquiv.toLp 2 (Fin 4 → ℝ)).symm.trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) 0).trans
      ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin 3 → ℝ))))

theorem positionEquiv_apply (x : Momentum) : positionEquiv x = splitPosition x := by
  apply Prod.ext
  · rfl
  ext i
  change x ((0 : Fin 4).succAbove i) = x i.succ
  simp

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

end XuGap
