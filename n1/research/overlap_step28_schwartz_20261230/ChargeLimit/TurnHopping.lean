import ChargeLimit.TurnDiagonal
import ChargeLimit.TurnPlace
import ChargeLimit.JointMass

/-! The physical hopping difference, complexified in both orientations. -/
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

def mark (cut : Lattice N) (k : Fin 4) (x : Lattice N) : ℂ :=
  if x k = cut k then -1 else 1

lemma mark_norm (cut : Lattice N) (k : Fin 4) (x : Lattice N) :
    ‖mark cut k x‖ = 1 := by unfold mark; split <;> simp

def block (cut : Lattice N) (k : Fin 4) (A : Tree.Links N) (z : ℂ) (x : Lattice N) :=
  mark cut k x • (color (ray (vector A (x,k)) z) - 1)

def shift (N : ℕ+) (k : Fin 4) := Equiv.addRight (unitStep k : Lattice N)

def forward (cut : Lattice N) (k : Fin 4) (A : Tree.Links N) (z : ℂ) :=
  place (shift N k) (block cut k A z)

def backward (cut : Lattice N) (k : Fin 4) (A : Tree.Links N) (z : ℂ) :=
  (forward cut k A z)ᵀ

lemma backward_eq (cut : Lattice N) (k : Fin 4) (A : Tree.Links N) (z : ℂ) :
    backward cut k A z = place (shift N k).symm
      (fun x => (block cut k A z ((shift N k).symm x))ᵀ) := by
  ext p q
  simp only [backward,forward,place,Matrix.transpose_apply,Matrix.of_apply,
    Equiv.symm_apply_eq]
  by_cases he : shift N k q.1 = p.1
  · rw [← he,Equiv.symm_apply_apply]
    simp [eq_comm]
  simp [he,Ne.symm he]

lemma forward_real (cut : Lattice N) (k : Fin 4) (A : Tree.Links N) (t : ℝ) :
    forward cut k A t = hopping cut (Tree.lift A t) k - hopping cut (trivialField N) k := by
  ext p q
  simp only [forward,place,block,Matrix.of_apply,Matrix.smul_apply,Matrix.sub_apply,
    real_color,Matrix.one_apply,hopping,mark,smul_eq_mul,trivialField,adjoint_one]
  change (if p.1 + unitStep k = q.1 ∧ _ then _ else _) = _
  by_cases hx : p.1 + unitStep k = q.1
  · by_cases hs : p.2.1 = q.2.1
    · simp only [hx,hs,true_and,if_true,one_mul,mul_sub]
      rfl
    simp [hs]
  simp [hx]

lemma backward_real (cut : Lattice N) (k : Fin 4) (A : Tree.Links N) (t : ℝ) :
    backward cut k A t = star (hopping cut (Tree.lift A t) k) -
      star (hopping cut (trivialField N) k) := by
  rw [backward,forward_real]
  have hr (V : GaugeField N) : (hopping cut V k)ᵀ = star (hopping cut V k) := by
    ext p q
    simp only [Matrix.transpose_apply,Matrix.star_apply,hopping,Matrix.of_apply,
      Matrix.one_apply,apply_ite star,star_mul,star_one,star_zero,star_neg,adjoint_real]
    split_ifs <;> ring
  rw [Matrix.transpose_sub,hr,hr]

end ChargeLimit.ComplexLink
