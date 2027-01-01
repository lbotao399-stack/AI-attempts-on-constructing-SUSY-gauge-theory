import ChargeLimit.HaarSite
import ChargeLimit.VertexSign

/-! Rotation of a transverse Pauli generator through one normalized axis. -/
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

lemma exchange {i j : Fin 3} (h : i ≠ j) :
    pauli j * pauli i = -(pauli i * pauli j) := by
  have he := congrArg (fun m => m * pauli i) (FreeHessian.anti h)
  simp only [Matrix.mul_assoc,pauli_sq,Matrix.mul_one,Matrix.neg_mul] at he
  exact (neg_eq_iff_eq_neg.mp he.symm)

lemma rotate_pauli {i j : Fin 3} (h : i ≠ j) (t : ℝ) :
    inward (old j t) (pauli i) = pauli i * (arc j (-t)).val := by
  have he (s : ℝ) : ((arc j s)⁻¹).val * pauli i = pauli i * (arc j s).val := by
    rw [← Equation.arc_neg]
    simp only [arc,Real.cos_neg,Real.sin_neg,Complex.ofReal_neg,mul_neg,neg_smul,Matrix.add_mul,
      Matrix.neg_mul,Matrix.smul_mul,Matrix.one_mul,exchange h,smul_neg,neg_neg,Matrix.mul_add,
      Matrix.mul_smul,Matrix.mul_one]
  rw [inward,old,he,Matrix.mul_assoc]
  have hh : (arc j ((-1/2:ℝ)*t)).val * (arc j ((-1/2:ℝ)*t)).val = (arc j (-t)).val := by
    change (arc j _ * arc j _).val = _
    rw [← arc_add,show (-1/2:ℝ)*t + -1/2*t = -t by ring]
  rw [hh]

lemma transverse {i j k : Fin 3} (h : i ≠ j) (T : ℝ)
    (he : pauli i * pauli j = (Complex.I * (T:ℂ)) • pauli k) (t : ℝ) :
    inward (old j t) (pauli i) = (Real.cos t : ℂ) • pauli i +
      ((T * Real.sin t : ℝ):ℂ) • pauli k := by
  rw [rotate_pauli h]
  simp only [arc,Real.cos_neg,Real.sin_neg,Complex.ofReal_neg,Matrix.mul_add,Matrix.mul_smul,
    Matrix.mul_one,he,smul_smul,Complex.ofReal_mul]
  congr 2
  linear_combination - (T:ℂ) * (Real.sin t:ℂ) * Complex.I_mul_I

end ChargeLimit.LocalHaar
