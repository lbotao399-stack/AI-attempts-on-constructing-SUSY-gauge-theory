import ChargeLimit.APEnergy
import ChargeLimit.APPeriodic

/-! Only the two ordered orientations of the transverse plane contribute. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Screening

open Matrix
open Propagator (fourier frequency momentum)
variable {N : ℕ+} {cut k l p q : Lattice N} {i j : Fin 4}
open Whitney (curl diff)

lemma fixed (cut x : Lattice N) (s : Bool) (he : i ≠ j) :
    shape cut j s (x + unitStep i) = shape cut j s x := by
  cases s <;> simp [shape,cosSite,sinSite,tone_step,he]

lemma profile_diff (x : Lattice N) (s : Bool) (a : Fin 3) (i j k l : Fin 4) :
    diff k (probe i (shape cut j s) a l) x =
      if a = 2 ∧ l = i ∧ k = j then diff j (shape cut j s) x else 0 := by
  by_cases he : k = j
  · subst k
    simp [diff,probe]
    split_ifs <;> simp_all
  simp [diff,probe,he,fixed cut x s he]

lemma plane_mass (cut : Lattice N) (s : Bool) (he : i ≠ j) (a : Fin 3) (k l : Fin 4) :
    Whitney.mass (curl (probe i (shape cut j s) a) k l) =
      (if a = 2 ∧ l = i ∧ k = j then Whitney.mass (diff j (shape cut j s)) else 0) +
      (if a = 2 ∧ k = i ∧ l = j then Whitney.mass (diff j (shape cut j s)) else 0) := by
  simp only [Whitney.mass,curl,Pi.sub_apply,profile_diff]
  split_ifs with h h'
  · exact (he (h.2.1.symm.trans h'.2.2)).elim
  all_goals simp

lemma kinetic (cut : Lattice N) (s : Bool) (he : i ≠ j) :
    Tree.kinetic (probe i (shape cut j s)) =
      2 * Whitney.mass (diff j (shape cut j s)) := by
  simp only [Tree.kinetic,Whitney.energy,Whitney.action,plane_mass cut s he]
  simp [ite_and,Finset.sum_ite_irrel,Finset.sum_add_distrib,two_mul]

end ChargeLimit.Screening
