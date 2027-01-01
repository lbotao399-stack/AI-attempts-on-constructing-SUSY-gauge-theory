import TargetDistinctPairContacts.Sharp
import TargetDistinctPairContacts.Panel

/-! A uniform estimate on all measurable coefficient arrays supported off a fixed physical neighborhood of the diagonal. -/

namespace TargetDistinctPairContacts
open YM.CF Filter
open Paper hiding factors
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
open TargetLocalPairMass
open TargetReconstruction
variable {p : ℕ → ℝ} {n : ℕ → ℕ → ℕ+} {b : ℕ → ℕ → ℝ} {e : ℕ → ℝ}
  {F : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}
variable {h : ℝ}

theorem exterior_weight (N : ℕ+) (d h a : ℝ) (x y : Paper.Lattice N) :
    0 ≤ 1 - hard d h a x y := by
  unfold hard
  split <;> norm_num

theorem off_diagonal (A : OneArray c p n b e) (hc : IsCutoff c) {m : ℕ} (hp : 0 < p m)
    (hh : 0 < h) (hb : ∀ (X : RawArray p n A.Z) ι, IsBare X A.mix ι → X.Bounded c b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ j in atTop, ∀ (r : Bool → ℂ),
      (∀ k, ∑ u, r u * A.Z m j (.bilinear u) (.bilinear k) = 1) →
      ∀ a : Slot (n m j) → Slot (n m j) → GaugeField (n m j * 2) → ℂ,
      (∀ u v, AEStronglyMeasurable (a u v) (gaugeMeasure (n m j * 2))) →
      (∀ᵐ U ∂gaugeMeasure (n m j * 2), ∀ u v, ‖a u v U‖ ≤
        1 - hard (p m) h (p m / n m j) u.1 v.1) →
      Integrable (response (b m j) c a) (gaugeMeasure (n m j * 2)) ∧
      (∫ U, ‖response (b m j) c a U‖ ∂gaugeMeasure (n m j * 2)) ≤
        1/8 * (size (p m / n m j) r)^2 * C := by
  obtain ⟨X,ι,hX⟩ := TargetBareTransport.presentation (p := p) A.blocks A.antisymmetric A.turns
  obtain ⟨C,hC,t⟩ := exterior X hc hp hh (A.blocks m) (hb X ι hX)
  refine ⟨C,hC,?_⟩
  filter_upwards [t] with j k r hr a ha g
  obtain ⟨f,z⟩ := adaptive (b m j) hc
    (fun x y => 1 - hard (p m) h (p m / n m j) x y) a ha g
  rw [complement] at z
  exact ⟨f,z.trans (k r hr).2⟩

end
end TargetDistinctPairContacts

#print axioms TargetDistinctPairContacts.exterior_weight
#print axioms TargetDistinctPairContacts.off_diagonal
