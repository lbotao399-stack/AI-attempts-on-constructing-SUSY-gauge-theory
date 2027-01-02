import PhysicalComparison.Multiplicity

/-! Map a lifted face to its original positive sorted plaquette. With the quotient labels retained this map is injective, including across the periodic seam. -/
namespace XuGap.PhysicalComparison
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualNativeSignedRootedPredictor851
open ActualNativeCanonicalLiftPath851
open ActualNativeFaceSelectorBall851 (nativeSupDist torusShift)
open ActualStoredFaceSelectorPrice851 (anchor)
open ActualU1GaugeAdmissionU01 (plaquetteGroup)
open ActualNativeCurvatureChord851 (chord)
open AxialSupply (Box site lift curvature)
open Step17Source.Occupied.Marked (ActualOldRawPatchFace432)
open PatchGap (Plaquette)
open scoped Classical
variable {n : ℕ} [NeZero n] {P W : ℕ} (R : ℕ) (b : Site n)
local notation "Faces" => ActualOldRawPatchFace432 (lift R (p:=P))

def physical (f : Faces) : Plaquette n := (site R b f.val.1,⟨f.val.2,f.property.1⟩)

theorem unique (h : P ≤ W*n) :
    Function.Injective (fun f : Faces => (copy h f.val.1, physical R b f)) := by
  intro x y he
  have hx : x.val.1 = y.val.1 :=
    recover R b h (congrArg Prod.fst he) (congrArg (fun v => v.2.1) he)
  have hd : x.val.2 = y.val.2 := congrArg (fun v => v.2.2.val) he
  exact Subtype.ext (Prod.ext hx hd)

theorem chord_read (U : Config n) (y : Site n) (i j : Fin 4) :
    chord (plaquetteGroup U y i j) = chord (AxialCopies.face U y i j) := by
  rw [AxialCopies.face,mul_inv_rev,← mul_assoc,plaquetteGroup]

theorem read (U : Config n) :
    curvature R b U P = ∑ f : Faces, TreeSlice.curvature U (physical R b f) := by
  unfold curvature
  exact Finset.sum_congr rfl fun _ _ => chord_read _ _ _ _

theorem bound (h : P ≤ W*n) (U : Config n) (v : Plaquette n → ℝ) (hv : ∀ p, 0 ≤ v p)
    (hp : ∀ f : Faces, TreeSlice.curvature U (physical R b f) ≤ v (physical R b f)) :
    curvature R b U P ≤ (W:ℝ)^4 * ∑ p, v p := by
  rw [read]
  refine (Finset.sum_le_sum (fun f _ => hp f)).trans ?_
  refine (JointBox.inject _ (unique R b h) (fun x => v x.2)
    (fun x => hv x.2)).trans (le_of_eq ?_)
  rw [Fintype.sum_prod_type]
  simp [Box]

end
end XuGap.PhysicalComparison
#print axioms XuGap.PhysicalComparison.physical
#print axioms XuGap.PhysicalComparison.unique
#print axioms XuGap.PhysicalComparison.chord_read
#print axioms XuGap.PhysicalComparison.read
#print axioms XuGap.PhysicalComparison.bound
