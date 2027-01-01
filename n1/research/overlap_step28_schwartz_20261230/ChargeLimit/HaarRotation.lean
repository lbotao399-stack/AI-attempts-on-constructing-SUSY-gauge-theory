import ChargeLimit.HaarAxes

/-! Explicit transverse rotations with the orientation of the article's Pauli matrices. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.LocalHaar

open Haar (Links law Edge)
open TreeHaar (Free fill)
open Force (chord)
open Chart.Coordinates (distance)
variable {E : Type} [Fintype E] {N : ℕ+} {β r R s κ : ℝ} {c : SU2 → ℝ}

open Tree (Vec Mat)
open Chart (link)
open Chart.Coordinates (log ambient)
variable {x y : Links E} {u v : Space E} {a b d : ℝ}

open scoped ContDiff

variable {g : SU2} {w z : Vec}

open Thermal.Model (inward)
open Adapter (old)
open Matrix

lemma rot01 (t : ℝ) :
    inward (old 1 t) (pauli 0) = (Real.cos t : ℂ) • pauli 0 + (Real.sin t : ℂ) • pauli 2 := by
  have he : pauli 0 * pauli 1 = (Complex.I * ((1:ℝ):ℂ)) • pauli 2 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [pauli,Matrix.mul_apply,Fin.sum_univ_two]
  simpa only [one_mul] using transverse (by decide : (0:Fin 3) ≠ 1) 1 he t

lemma rot02 (t : ℝ) :
    inward (old 2 t) (pauli 0) = (Real.cos t : ℂ) • pauli 0 + (-(Real.sin t : ℂ)) • pauli 1 := by
  have he : pauli 0 * pauli 2 = (Complex.I * ((-1:ℝ):ℂ)) • pauli 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [pauli,Matrix.mul_apply,Fin.sum_univ_two]
  simpa only [neg_one_mul,Complex.ofReal_neg] using transverse (by decide : (0:Fin 3) ≠ 2) (-1) he t

lemma rot12 (t : ℝ) :
    inward (old 2 t) (pauli 1) = (Real.cos t : ℂ) • pauli 1 + (Real.sin t : ℂ) • pauli 0 := by
  have he : pauli 1 * pauli 2 = (Complex.I * ((1:ℝ):ℂ)) • pauli 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [pauli,Matrix.mul_apply,Fin.sum_univ_two]
  simpa only [one_mul] using transverse (by decide : (1:Fin 3) ≠ 2) 1 he t

end ChargeLimit.LocalHaar
