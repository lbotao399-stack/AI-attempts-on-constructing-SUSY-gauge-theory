import TargetLocalPairMass.Charges

/-! Two different one-sided costs for dropping the scalar subtractions, including coincident sites. -/

namespace TargetLocalPairMass
open YM.CF Paper Filter
open scoped Matrix.Norms.L2Operator Topology
noncomputable section
open YM.Lattice YM.CF.Lat
attribute [local instance] opCStarAlgebra
variable {N : ℕ+}
open TargetCenteredSusceptibility hiding price
open TargetMassCoefficients MeasureTheory
open DoubledMassTarget DoubledMassNativePhase DoubledMassNativeJets
open DoubledMassNativeIntegrability
open scoped Real
variable {c : SU2 → ℝ}
open Matrix
open DoubledMassNativeReparam TargetWardResponse
open DoubledMassJet
open scoped ComplexOrder
open TargetBilinearContacts
variable (β : ℝ) (hc : IsCutoff c)
variable (g : Paper.Lattice N → Paper.Lattice N → ℝ)
theorem bounds {D : ℝ} (hg : ∀ x y, 0 ≤ g x y)
    (row : ∀ x, ∑ y, g x y ≤ D) (col : ∀ y, ∑ x, g x y ≤ D) :
    shiftedWindow β hc g ≤ rawWindow β hc g + 18 * D * Fintype.card (Paper.Lattice N) ∧
    rawWindow β hc g ≤ shiftedWindow β hc g +
      3 * D * (12 * (Fintype.card (Paper.Lattice N) : ℝ) + 2 * ‖oddMass N β c‖) := by
  obtain ⟨a,b,u⟩ := charges β hc g row col
  have w : 0 ≤ ∑ x, ∑ y, g x y := Finset.sum_nonneg fun x _ =>
    Finset.sum_nonneg fun y _ => hg x y
  have f : 0 ≤ ∑ x, ∑ y, g x y * marginal β hc x := Finset.sum_nonneg fun x _ =>
    Finset.sum_nonneg fun y _ => mul_nonneg (hg _ _) (marginal_nonneg β hc _)
  have k : 0 ≤ ∑ x, ∑ y, g x y * marginal β hc y := Finset.sum_nonneg fun x _ =>
    Finset.sum_nonneg fun y _ => mul_nonneg (hg _ _) (marginal_nonneg β hc _)
  rw [identity]
  constructor <;> linarith

theorem coarse_costs (hg : ∀ x y, 0 ≤ g x y ∧ g x y ≤ 1) :
    shiftedWindow β hc g ≤ rawWindow β hc g +
      18 * (Fintype.card (Paper.Lattice N) : ℝ)^2 ∧
    rawWindow β hc g ≤ shiftedWindow β hc g +
      3 * (Fintype.card (Paper.Lattice N) : ℝ) *
        (12 * (Fintype.card (Paper.Lattice N) : ℝ) + 2 * ‖oddMass N β c‖) := by
  have cap (f : Paper.Lattice N → ℝ) (u : ∀ x, f x ≤ 1) :
      ∑ x, f x ≤ (Fintype.card (Paper.Lattice N) : ℝ) := by
    refine (Finset.sum_le_sum fun x _ => u x).trans ?_
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
  obtain ⟨a,b⟩ := bounds β hc g (fun x y => (hg x y).1)
    (fun x => cap _ (fun y => (hg x y).2)) (fun y => cap _ (fun x => (hg x y).2))
  exact ⟨by linarith,b⟩

end
end TargetLocalPairMass

#print axioms TargetLocalPairMass.bounds
#print axioms TargetLocalPairMass.coarse_costs
