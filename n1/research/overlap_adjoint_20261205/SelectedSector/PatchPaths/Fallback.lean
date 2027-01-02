import PatchPaths.Average

/-! Compare any two lifted frames by using the same ordered path at both endpoints. Averaging over the reference endpoint yields a single alignment rotation. -/
namespace XuGap.PatchPaths
noncomputable section
open scoped BigOperators

open Function (update)
variable {p : ℕ}
open ActualFiniteSU2OverlapU01 ActualNativeSignedRootedPredictor851
open ActualNativeCanonicalLiftPath851
open ActualNativeSignedPathStokes948 (signedTransport stepUnit)
open ActualNativePathEdit948 (signedTransport_append)
open ActualNativeCurvatureChord851 (chord)
open ActualU1GaugeAdmissionU01 (plaquetteGroup)
open Step17Source.Occupied.Marked (actualOldRawPatchUnit432 ActualOldRawPatchEdge432 ActualOldRawPatchFace432)
open AxialSupply (Box room up site lift rise stay axis_more axis_less reaches)
open Step17Source.Occupied.HardTwo (FrameOrder actualOrderedLiftRoute actualOrderedRelativeEndpoint)
open scoped Classical
variable {n : ℕ} [NeZero n] (R : ℕ) (b : Site n) (U : Config n)
variable (g : Box p → SU2) (σ : FrameOrder)
open AxialCopies (distance relative left_iso right_iso)

variable (h : Box p → SU2)

theorem discrepancy (a x : Box p) :
    distance (h x) (h a * (g a)⁻¹ * g x) ≤
      excess R b U h σ a x + excess R b U g σ a x := by
  have e : h a * word R b U σ a x = (h a * (g a)⁻¹) * (g a * word R b U σ a x) := by
    rw [mul_assoc,inv_mul_cancel_left]
  refine (AxialCopies.triangle _ (h a * word R b U σ a x) _).trans ?_
  refine add_le_add (AxialCopies.reverse _ _).le (le_of_eq ?_)
  rw [e,left_iso]
  rfl

theorem fallback [Nonempty (Box p)] :
    ∃ c : SU2, (∑ x, distance (h x) (c * g x)) ≤
      (p:ℝ) * (links R b U h + links R b U g) := by
  have high : (∑ a : Box p, ∑ x, distance (h x) (h a * (g a)⁻¹ * g x)) ≤
      ∑ _ : Box p, (p:ℝ) * (links R b U h + links R b U g) := by
    refine (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun x _ =>
      discrepancy R b U g 1 h a x).trans ?_
    simp only [Finset.sum_add_distrib]
    refine (add_le_add (ordered R b U h 1) (ordered R b U g 1)).trans (le_of_eq ?_)
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_add,mul_add]
  obtain ⟨a,_,ha⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty high
  exact ⟨h a * (g a)⁻¹,ha⟩

end
end XuGap.PatchPaths
#print axioms XuGap.PatchPaths.discrepancy
#print axioms XuGap.PatchPaths.fallback
