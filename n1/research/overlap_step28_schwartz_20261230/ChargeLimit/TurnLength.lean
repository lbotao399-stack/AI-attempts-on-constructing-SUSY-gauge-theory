import ChargeLimit.TurnDiagonal
import ChargeLimit.TurnSparse
import ChargeLimit.JointMass

/-! Total angle scale and the directional energy of a single hopping layer. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.ComplexLink

open Matrix
open Tree (Vec Mat)
variable {i j a b : Fin 3} {z : ℂ} {v : Vec}

open Relative (Bound)
open Propagator (green)
variable {N : ℕ+} {cut : Lattice N} {k : Fin 4} {A : Tree.Links N}
variable {u : Lattice N → ℝ} {L : Lattice N → Color} {s : ℝ}

open Chart.Coordinates (vector vector_bound total_nonneg total_norm)
variable {x : Lattice N} {P : Patch}

def length (A : Tree.Links N) := Real.sqrt (Forest.mass A)

lemma length_nonneg (A : Tree.Links N) : 0 ≤ length A := Real.sqrt_nonneg _

lemma length_sq (A : Tree.Links N) : length A ^ 2 = Forest.mass A :=
  Real.sq_sqrt (total_nonneg _)

lemma length_norm (A : Tree.Links N) : ‖A‖ ≤ length A :=
  Real.le_sqrt_of_sq_le (total_norm _)

lemma length_scale (A : Tree.Links N) (t : ℝ) : length (t • A) = |t| * length A := by
  rw [length,Chart.Coordinates.total_smul,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs]
  rfl

lemma layer (A : Tree.Links N) (k : Fin 4) :
    ∑ x, ‖vector A (x,k)‖^2 ≤ length A^2 := by
  rw [length_sq]
  refine (Finset.sum_le_sum fun x _ => Chart.Coordinates.vector_sq (vector A (x,k))).trans ?_
  rw [Finset.sum_comm,Forest.mass]
  refine Finset.sum_le_sum fun a _ => ?_
  exact Finset.single_le_sum (f:=fun i => Whitney.mass (A a i))
    (fun i _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ k)

def cost (P : Patch) (A : Tree.Links N) (z : ℂ) (k : Fin 4) (x : Lattice N) :=
  P.K * (‖vector A (x,k)‖ * ‖z‖)

lemma layer_bound (P : Patch) (A : Tree.Links N) (z : ℂ) (k : Fin 4) :
    ∑ x, (cost P A z k x)^2 ≤ (P.K * (length A * ‖z‖))^2 := by
  simp only [cost,mul_pow,← Finset.mul_sum,← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (layer _ _) (sq_nonneg _)) (sq_nonneg _)

lemma Small.back (h : Small L u) (σ : Equiv.Perm (Lattice N)) :
    Small (fun x => (L (σ.symm x))ᵀ) (fun x => u (σ.symm x)) :=
  ⟨fun x i j => h.bound (σ.symm x) j i,fun x i => h.diagonal (σ.symm x) i⟩

end ChargeLimit.ComplexLink
