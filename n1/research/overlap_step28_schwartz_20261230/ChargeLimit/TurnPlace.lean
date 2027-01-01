import ChargeLimit.TurnComplex
import ChargeLimit.RelativeBound
import ChargeLimit.TreeHaarCount

/-! A color block per site, placed on a translated diagonal with no row multiplicity. -/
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

def place (f : Lattice N → Lattice N) (L : Lattice N → Color) : FieldOp N :=
  Matrix.of fun p q => if f p.1 = q.1 ∧ p.2.1 = q.2.1 then L p.1 p.2.2 q.2.2 else 0

lemma rows (f : Lattice N → Lattice N) (L : Lattice N → Color) (p : Component N) :
    ∑ q, ‖place f L p q‖ = ∑ b, ‖L p.1 p.2.2 b‖ := by
  rw [Fintype.sum_prod_type]
  refine (Finset.sum_eq_single (f p.1) ?_ (by simp)).trans ?_
  · intro x _ hx
    simp [place,Ne.symm hx]
  rw [Fintype.sum_prod_type]
  simp only [place,Matrix.of_apply,true_and]
  rw [Finset.sum_eq_single p.2.1]
  · simp
  · intro i _ hi
    simp [Ne.symm hi]
  simp

lemma same_color (f : Lattice N → Lattice N) (L : Lattice N → Color) (p : Component N) :
    (∑ q, if p.2.2 = q.2.2 then ‖place f L p q‖ else 0) = ‖L p.1 p.2.2 p.2.2‖ := by
  rw [Fintype.sum_prod_type]
  refine (Finset.sum_eq_single (f p.1) ?_ (by simp)).trans ?_
  · intro x _ hx
    simp [place,Ne.symm hx]
  rw [Fintype.sum_prod_type]
  simp only [place,Matrix.of_apply,true_and]
  rw [Finset.sum_eq_single p.2.1]
  · simp
  · intro i _ hi
    simp [Ne.symm hi]
  simp

lemma repeat_spin (g : Lattice N → ℝ) :
    (∑ p : Component N, g p.1) = 12 * ∑ x, g x := by
  rw [Fintype.sum_prod_type,Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by simp [Fintype.card_prod]

end ChargeLimit.ComplexLink
