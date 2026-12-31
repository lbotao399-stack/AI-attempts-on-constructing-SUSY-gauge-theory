import AxialCopies.Grid

/-! Choose one common lower corner by subtracting the radius. A signed displacement in the ball then has each lifted coordinate between zero and twice the radius. -/
namespace XuGap.AxialCopies
noncomputable section
open scoped BigOperators

open ActualU1AdjointAlgebraU01 ActualFiniteSU2OverlapU01 ActualU1GaugeAdmissionU01
open ActualNativeCurvatureChord851 ActualNativeAdjointPathLipschitz851
open ActualNativeAdditiveAxialCurl851 ActualNativeLocalGapRow851
open ActualNativeNonabelianPathStokes948 (transport)
variable {n : ℕ} [NeZero n]

open ActualNativeAxialWitnessGenerator851
open ActualNativeFaceSelectorBall851 hiding Site
open ActualStoredFaceSelectorPrice851 (anchor)
open OccupiedCover (distance_le distance_self distance_symm distance_add distance_reverse)
variable {B R : ℕ} {b x y : Site n}

def lowerCorner (x : Site n) (R : ℕ) :=
  site (fun i => anchor x i - (R:ZMod n))

theorem lower_anchor (x : Site n) (R : ℕ) (i : Fin 4) :
    anchor (lowerCorner x R) i = anchor x i - (R:ZMod n) := by
  rw [lowerCorner,grid]

theorem lower_distance (x : Site n) (R : ℕ) :
    nativeSupDist (anchor x) (anchor (lowerCorner x R)) ≤ R := by
  refine distance_le (r := fun _ => -(R:ℤ)) ?_ (fun _ => by simp)
  funext i
  simp [torusShift,lower_anchor,sub_eq_add_neg]

theorem offset_ball (hn : 2*R+1 < n) (hy : nativeSupDist (anchor x) (anchor y) ≤ R)
    (i : Fin 4) : offsets (lowerCorner x R) y i ≤ 2*R := by
  obtain ⟨r,e,h⟩ := nativeSupSpec (anchor x) (anchor y)
  have k := abs_le.mp ((h i).trans (Int.ofNat_le.mpr hy))
  have d : 0 ≤ (R:ℤ)+r i := by omega
  have b : ((R:ℤ)+r i).toNat ≤ 2*R := by omega
  have q : (offsets (lowerCorner x R) y i : ZMod n) =
      (((R:ℤ)+r i).toNat:ZMod n) := by
    rw [offset_cast,lower_anchor,← e,torusShift,← Int.cast_natCast (R := ZMod n) ((R:ℤ)+r i).toNat,
      Int.toNat_of_nonneg d,
      Int.cast_add,Int.cast_natCast]
    abel
  have v := congrArg ZMod.val q
  rw [ZMod.val_natCast_of_lt (offset_lt _ _ _),ZMod.val_natCast_of_lt (by omega)] at v
  exact v.le.trans b

theorem ball_lift (hn : 2*R+1 < n) {A : Finset (Link n)}
    (h : ∀ e ∈ A, nativeSupDist (anchor x) (anchor e.1) ≤ R) :
    PhysicalWindows.lifted (lowerCorner x R) A (2*R) := by
  intro e he
  have a := offset_ball hn (h _ he)
  exact ⟨a,lt_of_le_of_lt (Nat.add_le_add_right (a e.2) _) hn⟩

end
end XuGap.AxialCopies
#print axioms XuGap.AxialCopies.lowerCorner
#print axioms XuGap.AxialCopies.lower_anchor
#print axioms XuGap.AxialCopies.lower_distance
#print axioms XuGap.AxialCopies.offset_ball
#print axioms XuGap.AxialCopies.ball_lift
