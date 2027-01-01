import TargetBilinearContacts.Wrapped

/-! The partition of unity is used before summation over sites. All bounds refer to a fixed physical period. -/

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
theorem original (X : RawArray p n F) (hc : IsCutoff c) {m : ℕ} (hp : 0 < p m)
    (j : ℕ) (h : Blocks (F m j)) (u : Bool) :
    X.value c b m j (singleton X hp u) =
      singleMode (n m j) (p m / n m j) (b m j) c (F m j) u := by
  rw [first_reading _ _ _ hc h]
  simp only [RawArray.value, singleton, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    mul_one, wrap_site X hp j h]
  change read (n m j) (b m j) c hc
    (∑ x, ((p m / n m j : ℝ) : ℂ)^4 • site (F m j) u x) = _
  rw [← Finset.smul_sum, map_smul, smul_eq_mul]
  rfl

theorem two_bounds (X : RawArray p n F) (hc : IsCutoff c) {m : ℕ} (hp : 0 < p m)
    (h : ∀ j, Blocks (F m j)) (hb : X.Bounded c b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ j in atTop, ∀ u,
      ‖singleMode (n m j) (p m / n m j) (b m j) c (F m j) u‖ ≤ C := by
  obtain ⟨s,hs⟩ := hb m _ (apart X hp true)
  obtain ⟨t,ht⟩ := hb m _ (apart X hp false)
  refine ⟨max 0 (max s t),le_max_left _ _,?_⟩
  filter_upwards [hs,ht] with j hj kj u
  rw [← original X hc hp j (h j) u]
  cases u
  · exact kj.trans ((le_max_right s t).trans (le_max_right _ _))
  · exact hj.trans ((le_max_left s t).trans (le_max_right _ _))

end
end TargetBilinearContacts

#print axioms TargetBilinearContacts.original
#print axioms TargetBilinearContacts.two_bounds
