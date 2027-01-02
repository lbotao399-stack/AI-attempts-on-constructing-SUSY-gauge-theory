import AxialSupply.Directions

/-! The sorted interior sum agrees exactly with the four-vertex lifted face subtype of the raw geometry, including repetitions after projection. -/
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

theorem subtype_sum {α : Type} [Fintype α] {q : α → Prop} [Fintype (Subtype q)]
    (P : α → Prop) [DecidablePred P] (h : ∀ x, P x ↔ q x) (f : α → ℝ) :
    (∑ x, if P x then f x else 0) = ∑ x : Subtype q, f x.val := by
  rw [← Finset.sum_filter]
  apply Finset.sum_subtype
  intro x
  simp [h]

theorem interior (x : Box p) (i j : Fin 4) :
    (i < j ∧ room x i ∧ room x j) ↔
    (i < j ∧
      (∃ y : Box p, lift R y = lift R x + actualOldRawPatchUnit432 i) ∧
      (∃ y : Box p, lift R y = lift R x + actualOldRawPatchUnit432 j) ∧
      (∃ y : Box p, lift R y = lift R x + actualOldRawPatchUnit432 i + actualOldRawPatchUnit432 j)) := by
  constructor
  · rintro ⟨h,hi,hj⟩
    refine ⟨h,⟨_,lifted R hi⟩,⟨_,lifted R hj⟩,up (up x i) j,?_⟩
    rw [lifted R ((free x h.ne').mpr hj),lifted R hi]
  rintro ⟨h,⟨_,hi⟩,⟨_,hj⟩,_⟩
  exact ⟨h,available R hi,available R hj⟩

def curvature (p : ℕ) :=
  ∑ f : ActualOldRawPatchFace432 (lift R (p:=p)),
    chord (plaquetteGroup U (site R b f.val.1) f.val.2.1 f.val.2.2)

theorem sorted_faces (p : ℕ) : sorted R b U p = curvature R b U p := by
  unfold curvature
  rw [← subtype_sum (fun t : Box p × Fin 4 × Fin 4 =>
      t.2.1 < t.2.2 ∧ room t.1 t.2.1 ∧ room t.1 t.2.2)
      (fun t => interior R t.1 t.2.1 t.2.2)
      (fun t => chord (plaquetteGroup U (site R b t.1) t.2.1 t.2.2))]
  simp only [Fintype.sum_prod_type]
  unfold sorted
  rw [Finset.sum_comm (f:=fun x : Box p => fun i => ∑ j : Fin 4,
    if i < j ∧ room x i ∧ room x j then chord (plaquetteGroup U (site R b x) i j) else 0)]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  simp only [price,ite_and]

end
end XuGap.AxialSupply
#print axioms XuGap.AxialSupply.subtype_sum
#print axioms XuGap.AxialSupply.interior
#print axioms XuGap.AxialSupply.curvature
#print axioms XuGap.AxialSupply.sorted_faces
