import JointBox.Sum

/-! Place an entire small patch by adding a coordinatewise nonnegative offset in a larger lifted box. The shift acts before periodic evaluation. -/
namespace XuGap.JointBox
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualNativeSignedRootedPredictor851
open ActualNativeCanonicalLiftPath851 ActualOldReverseRawTaggedPredictor432
open ActualNativeSignedPathStokes948 (signedTransport stepUnit)
open ActualNativePathEdit948 (signedTransport_append)
open ActualNativeCurvatureChord851 (chord)
open ActualU1GaugeAdmissionU01 (plaquetteGroup)
open AxialSupply (Box lift site room up rise stay)
open PatchPaths (edge links edge_nonneg links_nonneg)
open AxialCopies (distance relative left_iso right_iso)
open Step17Source.Occupied.Marked Step17Source.Occupied.HardTwo
open scoped Classical
variable {p q : ℕ}
variable {n : ℕ} [NeZero n] (R : ℕ) (b : Site n) (U : Config n)

abbrev Offset := Fin 4 → ℕ

def fits (q : ℕ) (o : Offset) := ∀ i, o i ≤ q

def insertAt {o : Offset} (ho : fits q o) (x : Box p) : Box (p+q) :=
  fun i => ⟨(x i).val + o i, Nat.add_lt_add_of_lt_of_le (x i).isLt (ho i)⟩

theorem distinct {o : Offset} (ho : fits q o) : Function.Injective (insertAt (p:=p) ho) := by
  intro x y h
  funext i
  exact Fin.ext (Nat.add_right_cancel (congrArg Fin.val (congrFun h i)))

def center (o : Offset) := endSigned b (canonicalRoute (fun i => (o i:ℤ)))

theorem centers {o : Offset} (ho : fits q o) (x : Box p) :
    site R b (insertAt ho x) = site R (center b o) x := by
  have h : lift R (insertAt ho x) = (fun i => (o i:ℤ)) + lift R x := by
    funext i
    simp only [lift,insertAt,Pi.add_apply]
    omega
  rw [site,h,SignedRows.composed_site]
  rfl

theorem space {o : Offset} (ho : fits q o) {x : Box p} {i : Fin 4} (h : room x i) :
    room (insertAt ho x) i := by
  have a := ho i
  unfold room at h ⊢
  simp only [insertAt]
  omega

theorem neighbor {o : Offset} (ho : fits q o) {x : Box p} {i : Fin 4} (h : room x i) :
    insertAt ho (up x i) = up (insertAt ho x) i := by
  funext j
  apply Fin.ext
  by_cases e : j = i
  · subst j
    rw [rise (space ho h)]
    simp only [insertAt,rise h]
    omega
  rw [stay _ e]
  simp [insertAt,stay x e]

end
end XuGap.JointBox
#print axioms XuGap.JointBox.Offset
#print axioms XuGap.JointBox.fits
#print axioms XuGap.JointBox.insertAt
#print axioms XuGap.JointBox.distinct
#print axioms XuGap.JointBox.center
#print axioms XuGap.JointBox.centers
#print axioms XuGap.JointBox.space
#print axioms XuGap.JointBox.neighbor
