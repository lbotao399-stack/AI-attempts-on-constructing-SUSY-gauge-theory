import ChargeLimit.SlideTranslate

/-! Four actual SU(2) conjugations sum to zero on every traceless two by two velocity matrix. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Thermal

open Laplace (action prefactor mean partition heat rate Vanishes)
open TreeHaar (Free fill)
open Haar (law)
variable {N : ℕ+} {c : SU2 → ℝ} {s t β ε κ : ℝ}

namespace Model
open Tree (Tangent)
open Forest (optimum)
open Laplace (point Ambient)
open Haar (Edge)
variable {P : ℝ → GaugeField N} {A : Tree.Links N} {D : Tree.Links (N*2)}

open Matrix

def quarter (a : Fin 3) := arc a (Real.pi/2)

lemma spin (a : Fin 3) : (quarter a).val = Complex.I • pauli a := by
  simp [quarter,arc,Real.sin_pi_div_two,Real.cos_pi_div_two]

lemma spin_inv (a : Fin 3) : ((quarter a)⁻¹).val = (-Complex.I) • pauli a := by
  rw [quarter,← Equation.arc_neg]
  simp [arc,Real.sin_pi_div_two,Real.cos_pi_div_two]

def inward (g : SU2) (X : Tree.Mat) := (g⁻¹).val * X * g.val

lemma turn (a : Fin 3) (X : Tree.Mat) : inward (quarter a) X = pauli a * X * pauli a := by
  rw [inward,spin,spin_inv,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    neg_mul,Complex.I_mul_I,neg_neg,one_smul]

theorem twirl {X : Tree.Mat} (h : trace X = 0) :
    inward 1 X + inward (quarter 0) X + inward (quarter 1) X + inward (quarter 2) X = 0 := by
  have he : X 1 1 = -X 0 0 := by rw [trace_fin_two] at h; linear_combination h
  rw [turn,turn,turn,show inward 1 X = X by simp [inward]]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.add_apply,Matrix.mul_apply,Fin.sum_univ_two,Matrix.zero_apply] <;>
    simp [pauli,he] <;> ring_nf <;> simp

def velocityMatrix (D : Tree.Links (N*2)) : Fields N :=
  fun e => Tree.gen (vector D e)

def turned (g : SU2) (X : Fields N) : Fields N := fun e => inward g (X e)

theorem cancel (D : Tree.Links (N*2)) :
    turned 1 (velocityMatrix D) + turned (quarter 0) (velocityMatrix D) +
    turned (quarter 1) (velocityMatrix D) + turned (quarter 2) (velocityMatrix D) = 0 := by
  funext e
  exact twirl ((Tree.realize (vector D e)).traceless)

end Model

end ChargeLimit.Thermal
