import TargetBilinearContacts.Fixed

/-! One period of the actual OneArray. Neither a selected cutoff limit nor the uniform-order ProductBounds clause is invoked. -/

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
theorem at_scale (A : OneArray c p n b e) (hc : IsCutoff c) {m : ℕ} (hp : 0 < p m)
    (hh : 0 < h) (hb : ∀ (X : RawArray p n A.Z) ι, IsBare X A.mix ι → X.Bounded c b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ j in atTop, ∀ (r : Bool → ℂ) (B : ℝ),
      (∀ k, ∑ u, r u * A.Z m j (.bilinear u) (.bilinear k) = 1) →
      1 ≤ B → (Fintype.card (Paper.Lattice (n m j)) : ℝ) ≤ B^2 →
      size (p m / n m j) r ≤ B →
      ((literal (n m j) (p m / n m j) (b m j) c hc (mask hp hh)).re ≤ B^2 →
        rowPrice (n m j) (b m j) c ≤ (3+C)*B) ∧
      (rowPrice (n m j) (b m j) c ≤ B →
        |(literal (n m j) (p m / n m j) (b m j) c hc (mask hp hh)).re| ≤ (3+C)*B^2) := by
  obtain ⟨X,ι,hX⟩ := TargetBareTransport.presentation (p := p) A.blocks A.antisymmetric A.turns
  obtain ⟨C,hC,t⟩ := observations X hc hp hh (A.blocks m) (hb X ι hX)
  refine ⟨C,hC,?_⟩
  filter_upwards [t] with j hj r B hr k v f
  exact TargetBilinearContacts.compare hc (A.blocks m j) (by positivity)
    r hr _ hj.1 hj.2 hC k v f

theorem total_scale (β B C : ℝ) (h : 0 ≤ C) :
    total β 0 ((3+C)*B) ≤ (3+C) * total β 0 B := by
  have e : 0 ≤ (2+C) * shiftCost β 0 := by
    unfold shiftCost
    simp only [pow_zero]
    positivity
  unfold TargetWardResponse.total
  linarith

end
end TargetBilinearContacts

#print axioms TargetBilinearContacts.at_scale
#print axioms TargetBilinearContacts.total_scale
