import PatchGap.Range

/-! Move between the group-site coordinates and the modular coordinates of the physical distance. The base-relative offsets are unsigned only after the chosen torus shift. -/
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

def site (z : ActualNativeFaceSelectorBall851.Site n) : Site n :=
  (⟨(z 0).val,ZMod.val_lt _⟩,⟨(z 1).val,ZMod.val_lt _⟩,
    ⟨(z 2).val,ZMod.val_lt _⟩,⟨(z 3).val,ZMod.val_lt _⟩)

theorem grid (z : ActualNativeFaceSelectorBall851.Site n) : anchor (site z) = z := by
  funext i
  fin_cases i <;> simp [anchor,site]

theorem recover (x : Site n) : site (anchor x) = x :=
  Guarded.anchor_injective (grid _)

omit [NeZero n] in
theorem mod_sub (x b : Fin n) :
    (((x-b).val:ℕ) : ZMod n) = (x.val:ZMod n) - (b.val:ZMod n) := by
  rw [Fin.val_sub,ZMod.natCast_mod,Nat.cast_add,Nat.cast_sub b.isLt.le,ZMod.natCast_self]
  abel

omit [NeZero n] in
theorem offset_cast (b x : Site n) (i : Fin 4) :
    (offsets b x i : ZMod n) = anchor x i - anchor b i := by
  fin_cases i <;> exact mod_sub _ _

omit [NeZero n] in
theorem offset_lt (b x : Site n) (i : Fin 4) : offsets b x i < n := by
  fin_cases i <;> exact Fin.isLt _

end
end XuGap.AxialCopies
#print axioms XuGap.AxialCopies.site
#print axioms XuGap.AxialCopies.grid
#print axioms XuGap.AxialCopies.recover
#print axioms XuGap.AxialCopies.mod_sub
#print axioms XuGap.AxialCopies.offset_cast
#print axioms XuGap.AxialCopies.offset_lt
