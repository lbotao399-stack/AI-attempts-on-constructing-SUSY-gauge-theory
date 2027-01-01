import TargetEnclosingTest.Uniform
import TargetEnclosingTest.Rays

/-! One ball contains all the components and all their ordered derivatives. The containing ball has the exact fourth power Haar scaling. -/

namespace TargetEnclosingTest
noncomputable section
open GoT Filter Topology
open scoped SchwartzMap LineDeriv ContDiff
local notation "I4" => Fin 4
local notation "Tst" => GoT.Test
variable {J : Type*} [Fintype J]
open MeasureTheory

def region (B r : ℝ) : Set E4 := Metric.closedBall 0 ((B+1/4)*r)

def measureFactor (B : ℝ) : ℝ := (B+1/4)^4 * volume.real (Metric.closedBall (0:E4) 1)

theorem volume_region {B r : ℝ} (b : 0 ≤ B) (p : 0 < r) :
    volume.real (region B r) = measureFactor B * r^4 := by
  rw [region,measureFactor,Measure.real,
    Measure.addHaar_closedBall' volume _ (by positivity), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), finrank_euclideanSpace_fin, Measure.real]
  ring

theorem contained {A : Finset J} {x : J → E4} {r D : ℝ} (p : 0 < r)
    (b : ‖x‖ ≤ D*r) (a : I4 → ℂ) (i j k : I4) (t : List I4) :
    tsupport (jet t (tensor A x p a i j k)) ⊆ region D r := by
  intro y h
  obtain ⟨u,_,l⟩ := band p a (jet_support t _ h)
  rw [region,Metric.mem_closedBall,dist_zero_right]
  rw [dist_eq_norm] at l
  linarith [(norm_le_norm_sub_add y (x u)).trans
    (add_le_add l ((norm_le_pi_norm x u).trans b))]

theorem all_axes (J : Type*) [Fintype J] (D : ℝ) (n : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (a : I4) (A : Finset J) (x : J → E4) (r : ℝ) (p : 0 < r),
      ‖x‖ ≤ D*r → ∀ i j k (t : List I4), t.length = n → ∀ y : E4,
      ‖jet t (tensor A x p (direction a) i j k) y‖ ≤ (r⁻¹)^n * B := by
  choose b q f using fun a => all_jets J (direction a) D n
  obtain ⟨B,h⟩ := Finite.bddAbove_range b
  refine ⟨B,(q 0).trans (h (Set.mem_range_self 0)),?_⟩
  intro a A x r p l i j k t e y
  exact (f a A x r p l i j k t e y).trans
    (mul_le_mul_of_nonneg_left (h (Set.mem_range_self a)) (by positivity))

end
end TargetEnclosingTest

#print axioms TargetEnclosingTest.region
#print axioms TargetEnclosingTest.measureFactor
#print axioms TargetEnclosingTest.volume_region
#print axioms TargetEnclosingTest.contained
#print axioms TargetEnclosingTest.all_axes
