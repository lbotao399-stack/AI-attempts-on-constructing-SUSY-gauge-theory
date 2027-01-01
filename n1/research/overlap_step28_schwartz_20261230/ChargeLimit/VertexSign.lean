import ChargeLimit.VertexField

/-! Exact action of the Pauli half-turns on each ordered link chart. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.FreeHessian

open Haar (Links law Edge)
open TreeHaar (Free fill)
open Force (chord)
open Chart.Coordinates (distance)
variable {E : Type} [Fintype E] {N : ℕ+} {β r R s κ : ℝ} {c : SU2 → ℝ}

open Chart (Bounds)
open Chart.Coordinates (Control weighted)
open Forest (linkSq)
variable {V : GaugeField N} {F G : Links (Free N)}

open Chart (Field Index Near mask unit hessian action diag line block massRow farRow far)
open Asymptotic.Gaussian (Axis basis matrix determinant)
open Fluctuation (energy center)
open LocalHaar (put)

variable {i j : I N} (L : Bounds c)

open Chart (Box sq link field slot)
open Force (Face faces visits)
open scoped ContDiff
variable {X Y Z : Chart.Field N} {p : Face N} {u v : U N} {t : ℝ}

open Thermal.Model (quarter inward turn)

def parity (a b : Fin 3) : ℝ := if a = b then 1 else -1

lemma anti {a b : Fin 3} (h : a ≠ b) : pauli a * pauli b * pauli a = -pauli b := by
  fin_cases a <;> fin_cases b <;> first | exact (h rfl).elim | skip
  all_goals ext i j; fin_cases i <;> fin_cases j <;>
    simp [pauli,Matrix.mul_apply,Fin.sum_univ_two]

def spin (a : Fin 3) (g : SU2) := (quarter a)⁻¹ * g * quarter a

lemma spin_mul (a : Fin 3) (g h : SU2) :
    spin a (g*h) = spin a g * spin a h := by unfold spin; group

lemma spin_arc (a b : Fin 3) (t : ℝ) :
    spin a (arc b t) = arc b (parity a b * t) := by
  apply Subtype.ext
  change inward (quarter a) (arc b t).val = _
  rw [turn]
  by_cases he : a = b
  · subst b
    simp only [parity,if_true,one_mul,arc,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,
      Matrix.smul_mul,Matrix.mul_one,pauli_sq]
  simp only [parity,if_neg he,neg_one_mul,arc,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,
    Matrix.smul_mul,Matrix.mul_one,pauli_sq,anti he,Real.cos_neg,Real.sin_neg,Complex.ofReal_neg,
    mul_neg,neg_smul,smul_neg]

def signs (a : Fin 3) (v : Tree.Vec) : Tree.Vec := fun b => parity a b * v b

lemma spin_link (a : Fin 3) (v : Tree.Vec) : spin a (link v) = link (signs a v) := by
  simp only [Chart.link,Tree.chart,Tree.axis,Adapter.old,signs,spin_mul,spin_arc]
  simp only [mul_one,mul_left_comm (parity a _) (-1/2:ℝ)]

end ChargeLimit.FreeHessian
