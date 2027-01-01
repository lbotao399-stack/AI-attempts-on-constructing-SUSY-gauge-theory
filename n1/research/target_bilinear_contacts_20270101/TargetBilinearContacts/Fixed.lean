import TargetBilinearContacts.Equivalent

/-! The two tests and the finite exterior remainder are bounded at the same fixed period. First choose the band, then the constant, then allow every recovering row. -/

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
open TargetReconstruction
variable {p : ℕ → ℝ} {n : ℕ → ℕ → ℕ+} {b : ℕ → ℕ → ℝ} {e : ℕ → ℝ}
  {F : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}
variable {h : ℝ}
theorem observations (X : RawArray p n F) (hc : IsCutoff c) {m : ℕ} (hp : 0 < p m)
    (hh : 0 < h) (hz : ∀ j, Blocks (F m j)) (hb : X.Bounded c b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ j in atTop,
      (∀ u, ‖singleMode (n m j) (p m / n m j) (b m j) c (F m j) u‖ ≤ C) ∧
      ∀ u v, ‖zeroMode (n m j) (p m / n m j) (b m j) c (F m j) u v -
        probe (n m j) (p m / n m j) (b m j) c (F m j) (mask hp hh) u v‖ ≤ C := by
  obtain ⟨C,hC,e⟩ := two_bounds X hc hp hz hb
  obtain ⟨D,g⟩ := outer X hc hp hh hz hb
  refine ⟨max C D, hC.trans (le_max_left _ _),?_⟩
  filter_upwards [e,g] with j ej gj
  exact ⟨fun u => (ej u).trans (le_max_left _ _),fun u v => (gj u v).trans (le_max_right _ _)⟩

theorem fixed (X : RawArray p n F) (hc : IsCutoff c) {m : ℕ} (hp : 0 < p m)
    (hh : 0 < h) (hz : ∀ j, Blocks (F m j)) (hb : X.Bounded c b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ j in atTop, ∀ (r : Bool → ℂ),
      (∀ k, ∑ u, r u * F m j (.bilinear u) (.bilinear k) = 1) →
      ‖oddMass (n m j) (b m j) c‖ ≤ size (p m / n m j) r * C / 2 ∧
      |‖actualCenterSecond (n m j) (b m j) c‖ -
        3 * (Fintype.card (Paper.Lattice (n m j)) : ℝ) -
        (literal (n m j) (p m / n m j) (b m j) c hc (mask hp hh)).re| ≤
          err (size (p m / n m j) r) C := by
  obtain ⟨C,hC,e⟩ := observations X hc hp hh hz hb
  refine ⟨C,hC,?_⟩
  filter_upwards [e] with j hj r hr
  exact deviation hc (hz j) (by positivity) r hr _ hj.1 hj.2

end
end TargetBilinearContacts

#print axioms TargetBilinearContacts.observations
#print axioms TargetBilinearContacts.fixed
