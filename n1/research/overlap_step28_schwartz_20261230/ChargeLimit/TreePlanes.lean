import ChargeLimit.TreeGauge
import ChargeLimit.TreeNorm
import ChargeLimit.WhitneyEnergy
import ChargeLimit.ForceProduct

/-! Reconcile the two ordered orientations of the Maxwell form with the single orientation of the Wilson weight. -/
noncomputable section
open Paper Matrix Filter
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Tree
variable {N : ℕ+} {i j k : Fin 4} {x : Lattice N} {a b : Fin 3}

open Whitney (Sites Edges Faces curl down diff)
variable {U V : ℝ → GaugeField N} {A B : Links N} {u : ℝ → GaugeField (N*2)} {D : Links (N*2)}

def kinetic (A : Links N) := ∑ a, Whitney.energy (A a)

def flux (D : Links (N*2)) (p : Force.Face N) : Vec :=
  fun a => curl (D a) p.2.1 p.2.2 p.1

lemma plane (A : Edges N) :
    2 * (∑ i, ∑ j, if i < j then Whitney.mass (curl A i j) else 0) =
      Whitney.energy A := by
  rw [Whitney.energy,Whitney.action,two_mul]
  conv_lhs =>
    rhs
    rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rcases lt_trichotomy i j with h|h|h
  · simp [h,not_lt_of_ge h.le]
  · subst j; simp [Whitney.diag,Whitney.mass]
  rw [if_neg (not_lt_of_ge h.le),if_pos h,zero_add,Whitney.skew A i j]
  simp [Whitney.mass]

lemma total (D : Links (N*2)) :
    2 * (∑ p ∈ Force.faces N, lengthSq (flux D p)) = kinetic D := by
  simp only [lengthSq,flux,kinetic]
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [← plane,Force.faces,Finset.sum_filter,Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  split <;> simp [*,Whitney.mass]

end ChargeLimit.Tree
