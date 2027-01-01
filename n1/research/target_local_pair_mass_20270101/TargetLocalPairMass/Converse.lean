import TargetLocalPairMass.Forward

/-! A response price at the same scale also controls the positive hard-window reading. -/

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
open TargetReconstruction
variable {p : ℕ → ℝ} {n : ℕ → ℕ → ℕ+} {b : ℕ → ℕ → ℝ} {e : ℕ → ℝ}
  {F : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}
variable {h : ℝ}

theorem lower (A : OneArray c p n b e) (hc : IsCutoff c) {m : ℕ} (hp : 0 < p m)
    (hh : 0 < h) (hb : ∀ (X : RawArray p n A.Z) ι, IsBare X A.mix ι → X.Bounded c b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ j in atTop, ∀ (r : Bool → ℂ) (B : ℝ),
      (∀ k, ∑ u, r u * A.Z m j (.bilinear u) (.bilinear k) = 1) →
      1 ≤ B → (Fintype.card (Paper.Lattice (n m j)) : ℝ) ≤ B →
      size (p m / n m j) r ≤ B →
      rowPrice (n m j) (b m j) c ≤ B →
      ballSum (n m j) (p m / n m j) (b m j) hc (p m) h ≤ (45+C)*B^2 := by
  obtain ⟨C,k,u⟩ := at_scale A hc hp hh hb
  refine ⟨C,k,?_⟩
  filter_upwards [u] with j t r B hr l v f z
  have a := (abs_le.mp ((t r B hr l (by nlinarith) f).2 z)).2
  have o := ((price_iff (n m j) (b m j) hc B).mp z).1
  refine (ball_lower _ hc _ _ hp hh).trans ((add_le_add a (show _ ≤ 42*B^2 from ?_)).trans ?_)
  · calc
      _ ≤ 3*B*(12*B+2*B) := by gcongr
      _ = 42*B^2 := by ring
  · linarith

end
end TargetLocalPairMass

#print axioms TargetLocalPairMass.lower
