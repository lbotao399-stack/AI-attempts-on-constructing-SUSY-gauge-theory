import AxialSupply.Edges

/-! Axial comparison (10.1) in the complete lifted box with coefficient equal to the side. The estimate holds before and after any common left re-rooting for each candidate. -/
namespace XuGap.AxialSupply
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
variable {n : ℕ} [NeZero n] (R : ℕ) (b : Site n) (U : Config n)
open AxialCopies (distance relative triangle left_iso right_iso unit_chord)
open scoped Classical

theorem average (g : Box p → SU2) :
    (∑ a, displacement R b U a (g a)) ≤
      (Fintype.card (Box p) : ℝ) * ((p:ℝ) * curvature R b U p) := by
  have h := all_axes R b U p
  rw [sorted_faces,mul_assoc] at h
  refine le_trans (le_of_eq ?_) h
  simp only [← lifted_edges,energy]
  rw [Finset.sum_comm (f:=fun i => fun a : Box p => ∑ x, cost R b U 4 a x i)]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)

theorem curvature_nonneg (p : ℕ) : 0 ≤ curvature R b U p :=
  Finset.sum_nonneg (fun _ _ => Real.sqrt_nonneg _)

theorem root (g : Box p → SU2) (hp : 0 < p) {Cn : ℝ} (hc : (p:ℝ) ≤ Cn) :
    ∃ a, displacement R b U a (g a) ≤ Cn * curvature R b U p := by
  letI : Nonempty (Box p) := ⟨fun _ => ⟨0,hp⟩⟩
  have h : (∑ a, displacement R b U a (g a)) ≤
      ∑ _ : Box p, (p:ℝ) * curvature R b U p := by
    simpa using average R b U g
  obtain ⟨a,_,ha⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty h
  exact ⟨a,ha.trans (mul_le_mul_of_nonneg_right hc (curvature_nonneg R b U p))⟩

end
end XuGap.AxialSupply
#print axioms XuGap.AxialSupply.average
#print axioms XuGap.AxialSupply.curvature_nonneg
#print axioms XuGap.AxialSupply.root
