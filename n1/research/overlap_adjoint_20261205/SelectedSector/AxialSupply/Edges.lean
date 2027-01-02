import AxialSupply.Faces

/-! Each interior positive start-axis pair gives precisely one native edge with both lifted endpoints. A common left factor permits re-rooting at the specified center. -/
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
local notation "Edges" => ActualOldRawPatchEdge432 (lift R (p:=p))
local notation "Faces" => ActualOldRawPatchFace432 (lift R (p:=p))

abbrev Starts (p : ℕ) := {t : Box p × Fin 4 // room t.1 t.2}

def edgesEquiv : Starts p ≃ Edges where
  toFun t := ⟨(t.val.1,up t.val.1 t.val.2,t.val.2),lifted R t.property⟩
  invFun e := ⟨(e.val.1,e.val.2.2),available R e.property⟩
  left_inv _ := rfl
  right_inv e := by
    apply Subtype.ext
    obtain ⟨⟨x,y,i⟩,h⟩ := e
    change (x,up x i,i) = (x,y,i)
    have eq : up x i = y := injective R ((lifted R (available R h)).trans h.symm)
    rw [eq]

theorem complete (a x : Box p) : partialFrame R b U 4 a x = frame R b U a x := by
  have eq : clip 4 a x = a := by
    funext i
    simp [clip,i.isLt]
  rw [partialFrame,eq]

def displacement (a : Box p) (g : SU2) :=
  ∑ e : Edges, chord (g * frame R b U a e.val.1 * U (site R b e.val.1,e.val.2.2) *
    (g * frame R b U a e.val.2.1)⁻¹)

theorem lifted_edges (a : Box p) (g : SU2) :
    (∑ x, ∑ i, cost R b U 4 a x i) = displacement R b U a g := by
  rw [← Fintype.sum_prod_type']
  let f := fun t : Box p × Fin 4 =>
    distance (frame R b U a t.1 * U (site R b t.1,t.2)) (frame R b U a (up t.1 t.2))
  have eq : (∑ t : Box p × Fin 4, cost R b U 4 a t.1 t.2) = ∑ t : Starts p, f t.val := by
    simp only [cost,complete]
    exact subtype_sum (fun t : Box p × Fin 4 => room t.1 t.2) (fun _ => Iff.rfl) f
  rw [eq,displacement]
  apply Fintype.sum_equiv (edgesEquiv R)
  intro t
  rw [relative,mul_assoc,left_iso]
  rfl

end
end XuGap.AxialSupply
#print axioms XuGap.AxialSupply.Starts
#print axioms XuGap.AxialSupply.edgesEquiv
#print axioms XuGap.AxialSupply.complete
#print axioms XuGap.AxialSupply.displacement
#print axioms XuGap.AxialSupply.lifted_edges
