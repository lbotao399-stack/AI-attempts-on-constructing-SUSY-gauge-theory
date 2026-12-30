import TwistedVacuum.Reads
import TwistedVacuum.Boundary

/-! A common indexing of the face products for both integrals. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeContinuityU01
open scoped ComplexConjugate
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualMicroscopicRowsU01 XuGap.ActualU1WilsonFrameU01
open LatticeGap LatticeDag.Periodic
variable {n : ℕ} [NeZero n]
variable {a μ ν : Fin 4} {x : Site n}


abbrev Table (n : ℕ) (A : Type) := Site n → Fin 4 → Fin 4 → A

def allFaces (f : Table n ℝ) : ℝ := ∏ μ, ∏ ν, ∏ x, if μ < ν then f x μ ν else 1

omit [NeZero n] in
theorem allFaces_mul (f g : Table n ℝ) :
    allFaces (fun x i j => f x i j * g x i j) = allFaces f * allFaces g := by
  unfold allFaces
  simp only [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun μ _ => Finset.prod_congr rfl fun ν _ =>
    Finset.prod_congr rfl fun x _ => ?_
  split <;> simp

omit [NeZero n] in
theorem allFaces_congr {f g : Table n ℝ} (h : ∀ x μ ν, μ < ν → f x μ ν = g x μ ν) :
    allFaces f = allFaces g := by
  unfold allFaces
  refine Finset.prod_congr rfl fun μ _ => Finset.prod_congr rfl fun ν _ =>
    Finset.prod_congr rfl fun x _ => ?_
  split
  · exact h _ _ _ ‹_›
  · rfl

theorem density_product (β : ℝ) (S : Axes) (U : Config n) :
    density β S U = allFaces (cell β S U) := by
  unfold density allFaces
  rw [Finset.prod_comm]
  exact Finset.prod_congr rfl fun _ _ => Finset.prod_comm

omit [NeZero n] in
theorem allFaces_multiplier {ι : Type} [Fintype ι]
    (A : ι → ι → Table n ℝ) (h : ∀ x μ ν, Multiplier (fun i j => A i j x μ ν)) :
    Multiplier (fun i j => allFaces (A i j)) := by
  unfold allFaces
  apply multiplier_prod _ (fun μ i j => ∏ ν, ∏ x, if μ < ν then A i j x μ ν else 1)
  intro μ _
  apply multiplier_prod _ (fun ν i j => ∏ x, if μ < ν then A i j x μ ν else 1)
  intro ν _
  apply multiplier_prod _ (fun x i j => if μ < ν then A i j x μ ν else 1)
  intro x _
  by_cases e : μ < ν
  · simp only [if_pos e]
    exact h _ _ _
  · simp only [if_neg e]
    exact constant zero_le_one

#print axioms TwistedVacuum.Table
#print axioms TwistedVacuum.allFaces
#print axioms TwistedVacuum.allFaces_mul
#print axioms TwistedVacuum.allFaces_congr
#print axioms TwistedVacuum.density_product
#print axioms TwistedVacuum.allFaces_multiplier

end TwistedVacuum
end
