import TargetBilinearContacts.Scaled

/-! A one-sided local budget and the unrestricted Ward estimate have the same polynomial-growth requirement once the known row and site factors are included. -/

namespace TargetBilinearContacts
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
open TargetOverlapRow
open TargetForceContacts

open DoubledMassNativeReparam TargetWardResponse
open DoubledMassJet
open scoped ComplexOrder
variable {Z : Matrix Paper.Field Paper.Field ℂ}
theorem forward {B C q b V t : ℝ} (a : 1 ≤ B) (k : 0 ≤ C) (v : V ≤ B^2)
    (g : b ≤ B*C/2) (f : |q - 3*V - t| ≤ 5/8 * C * B^2) (l : t ≤ B^2) :
    √(1+2*q) + b ≤ (3+C)*B := by
  have p : 0 ≤ B := zero_le_one.trans a
  have h : √(1+2*q) ≤ (3+C/2)*B := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    have h1 : 1 ≤ B^2 := by nlinarith
    have u : 0 ≤ C^2*B^2 := by positivity
    have w : 0 ≤ C*B^2 := by positivity
    linarith [(abs_le.mp f).2]
  linarith

theorem backward {B C q b V t : ℝ} (k : 0 ≤ C) (v : V ≤ B^2)
    (v0 : 0 ≤ V) (q0 : 0 ≤ q) (b0 : 0 ≤ b)
    (f : |q - 3*V - t| ≤ 5/8 * C * B^2) (l : √(1+2*q) + b ≤ B) :
    |t| ≤ (3+C)*B^2 := by
  have h := (Real.sqrt_le_iff.mp (le_trans (le_add_of_nonneg_right b0) l)).2
  have w : 0 ≤ C*B^2 := by positivity
  obtain ⟨s,u⟩ := abs_le.mp f
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem compare {N : ℕ+} {β a B C : ℝ} (hc : IsCutoff c) (hz : Blocks Z) (ha : 0 < a)
    (r : Bool → ℂ) (hr : ∀ k, ∑ u, r u * Z (.bilinear u) (.bilinear k) = 1)
    (g : Space → Space → ℂ)
    (s : ∀ u, ‖singleMode N a β c Z u‖ ≤ C)
    (e : ∀ u v, ‖zeroMode N a β c Z u v - probe N a β c Z g u v‖ ≤ C)
    (k : 0 ≤ C) (b : 1 ≤ B) (v : (Fintype.card (Paper.Lattice N) : ℝ) ≤ B^2)
    (f : size a r ≤ B) :
    ((literal N a β c hc g).re ≤ B^2 → rowPrice N β c ≤ (3+C)*B) ∧
    (rowPrice N β c ≤ B → |(literal N a β c hc g).re| ≤ (3+C)*B^2) := by
  obtain ⟨u,w⟩ := deviation hc hz ha r hr g s e
  obtain ⟨t,l⟩ := errors b k (size_nonneg a r) f
  exact ⟨forward b k v (u.trans t) (w.trans l),
    backward k v (Nat.cast_nonneg _) (norm_nonneg _) (norm_nonneg (oddMass N β c))
      (w.trans l)⟩

end
end TargetBilinearContacts

#print axioms TargetBilinearContacts.forward
#print axioms TargetBilinearContacts.backward
#print axioms TargetBilinearContacts.compare
