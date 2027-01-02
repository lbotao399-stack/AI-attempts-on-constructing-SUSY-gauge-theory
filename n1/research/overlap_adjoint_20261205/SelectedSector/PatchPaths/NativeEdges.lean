import PatchPaths.Fallback

/-! The full edge bill is evaluated on the actual lifted positive-edge subtype, with no assumption on the chosen gauge. -/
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
local notation "Edges" => ActualOldRawPatchEdge432 (lift R (p:=p))
local notation "Faces" => ActualOldRawPatchFace432 (lift R (p:=p))

theorem exact_links :
    links R b U g =
      ∑ e : Edges, chord (g e.val.1 * U (site R b e.val.1,e.val.2.2) * (g e.val.2.1)⁻¹) := by
  unfold links
  rw [← Fintype.sum_prod_type']
  let f := fun t : Box p × Fin 4 => distance (g t.1 * U (site R b t.1,t.2)) (g (up t.1 t.2))
  have eq : (∑ t : Box p × Fin 4, edge R b U g t.1 t.2) =
      ∑ t : AxialSupply.Starts p, f t.val :=
    AxialSupply.subtype_sum (fun t : Box p × Fin 4 => room t.1 t.2) (fun _ => Iff.rfl) f
  rw [eq]
  apply Fintype.sum_equiv (AxialSupply.edgesEquiv R)
  intro t
  rw [relative]
  rfl

theorem axial (hp : 0 < p) :
    ∃ g : Box p → SU2, links R b U g ≤ (p:ℝ) * AxialSupply.curvature R b U p := by
  obtain ⟨a,ha⟩ := AxialSupply.root R b U (fun _ : Box p => 1) hp le_rfl
  refine ⟨AxialSupply.frame R b U a,?_⟩
  rw [exact_links]
  simpa only [AxialSupply.displacement,one_mul] using ha

end
end XuGap.PatchPaths
#print axioms XuGap.PatchPaths.exact_links
#print axioms XuGap.PatchPaths.axial
