import ChargeLimit.Periodic.Coercive

/-! Preconditioning on the incoming and outgoing labels. Both weights reference the actual periodic representative. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop.WindowBound

open Matrix
open FiniteDet (momentum slot)
open Screening (mesh mesh_pos)
open Infrared (z)
variable {N : ℕ+} {h m n K L : ℝ} {u v w : Space} {x y : Lattice N}
  {i j a b : Fin 4} {c : Root} {s : Bool} {t : ℂ}
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {σ : Equiv.Perm (Lattice N)} {Y : Lattice N → Mat I J}

def A (N : ℕ+) (I : Type) [DecidableEq I] (h : ℝ) : Mat (Lattice N × I) (Lattice N × I) :=
  diagonal (fun p => (weight h (momentum p.1):ℂ)⁻¹)

lemma selfadjoint (N : ℕ+) (I : Type) [DecidableEq I] (h : ℝ) :
    (A N I h)ᴴ = A N I h := by
  rw [A,diagonal_conjTranspose]
  simp

omit [Fintype J] [DecidableEq J] in
lemma left (h : ℝ) (σ : Equiv.Perm (Lattice N)) (Y : Lattice N → Mat I J) :
    A N I h * slot σ Y =
      slot σ (fun k => (weight h (momentum (σ k)):ℂ)⁻¹ • Y k) := by
  ext i j
  rw [A,diagonal_mul]
  simp only [slot,of_apply,Matrix.smul_apply,smul_eq_mul]
  split <;> simp_all

omit [Fintype I] [DecidableEq I] in
lemma right (h : ℝ) (σ : Equiv.Perm (Lattice N)) (Y : Lattice N → Mat I J) :
    slot σ Y * A N J h =
      slot σ (fun k => (weight h (momentum k):ℂ)⁻¹ • Y k) := by
  ext i j
  rw [A,mul_diagonal]
  simp only [slot,of_apply,Matrix.smul_apply,smul_eq_mul]
  split <;> simp [mul_comm]

lemma flat_sandwich (h : ℝ) (Y : Lattice N → Mat I J) :
    A N I h * slot (Equiv.refl _) Y * A N J h =
      slot (Equiv.refl _) (fun k => (denom 1 h (momentum k):ℂ)⁻¹ • Y k) := by
  rw [left,right]
  simp only [Equiv.refl_apply,smul_smul,← sq,inv_pow,← Complex.ofReal_pow,weight_sq]

end ChargeLimit.VectorLoop.WindowBound
