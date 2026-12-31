import ChargeLimit.Window
import ChargeLimit.Tests
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Euclidean volume in the exact coordinates of the target. -/
noncomputable section
open MeasureTheory
namespace ChargeLimit.Grid

theorem normalized {t : ℝ → ℝ} (ht : (∫ x, t x) = 1) :
    (∫ x : X, t (x 3) * tile Real.smoothTransition (fun i => x i.castSucc)) = 1 := by
  let F : Fin 4 → ℝ → ℝ := Fin.snoc (α:=fun _ : Fin 4 => ℝ → ℝ)
    (fun _ => window Real.smoothTransition) t
  have he (x : Fin 4 → ℝ) :
      t (x 3) * tile Real.smoothTransition (fun i => x i.castSucc) = ∏ i, F i (x i) := by
    rw [Fin.prod_univ_castSucc,mul_comm]
    simp only [F,Fin.snoc_castSucc,Fin.snoc_last,tile]
    rfl
  rw [← (PiLp.volume_preserving_toLp (Fin 4)).integral_comp
    (MeasurableEquiv.toLp 2 _).measurableEmbedding]
  change (∫ x : Fin 4 → ℝ, t (x 3) * tile Real.smoothTransition (fun i => x i.castSucc)) = 1
  simp_rw [he]
  rw [integral_fintype_prod_volume_eq_prod (E:=fun _ => ℝ) F,Fin.prod_univ_castSucc]
  simp only [F,Fin.snoc_castSucc,Fin.snoc_last,smooth_window,ht,Finset.prod_const_one,one_mul]

end ChargeLimit.Grid
