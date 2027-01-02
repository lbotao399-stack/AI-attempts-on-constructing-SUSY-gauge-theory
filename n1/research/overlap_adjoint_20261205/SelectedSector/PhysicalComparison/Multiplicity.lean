import JointBox.Output

/-! Resolve every lift into a periodic site and four quotient labels. The bound covers boxes larger than the period without identifying repeated plaquettes. -/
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

theorem projected (x : Box P) :
    torusShift (anchor b) (lift R x) = anchor (site R b x) := by
  have h : signedNet (canonicalRoute (lift R x)) = lift R x := funext (canonicalRoute_net _)
  rw [site,← SignedRows.route_site,h]

theorem same_residue {x y : Box P} (h : site R b x = site R b y) (i : Fin 4) :
    (x i).val % n = (y i).val % n := by
  have e := congrFun ((projected R b x).trans ((congrArg anchor h).trans (projected R b y).symm)) i
  simp only [torusShift,lift,Int.cast_sub,Int.cast_natCast,add_right_inj,sub_left_inj] at e
  simpa only [ZMod.val_natCast] using congrArg ZMod.val e

def copy (h : P ≤ W*n) (x : Box P) : Box W :=
  fun i => ⟨(x i).val / n,(Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero (NeZero.ne n))).mpr
    ((x i).isLt.trans_le h)⟩

theorem recover (h : P ≤ W*n) {x y : Box P} (hc : copy h x = copy h y)
    (he : site R b x = site R b y) : x = y := by
  funext i
  apply Fin.ext
  have e : (x i).val / n = (y i).val / n := congrArg Fin.val (congrFun hc i)
  have ht := Nat.mod_add_div (x i).val n
  rw [same_residue R b he i,e,Nat.mod_add_div] at ht
  exact ht.symm

end
end XuGap.PhysicalComparison
#print axioms XuGap.PhysicalComparison.projected
#print axioms XuGap.PhysicalComparison.same_residue
#print axioms XuGap.PhysicalComparison.copy
#print axioms XuGap.PhysicalComparison.recover
