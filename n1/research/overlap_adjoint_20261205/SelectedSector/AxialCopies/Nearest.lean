import AxialCopies.Center

/-! A centered displacement of at most half a block projects to the stated root, also through the periodic boundary. This proves uniqueness for the native maximum distance. -/
namespace XuGap.AxialCopies
noncomputable section
open scoped BigOperators

open ActualU1AdjointAlgebraU01 ActualFiniteSU2OverlapU01 ActualU1GaugeAdmissionU01
open ActualNativeCurvatureChord851 ActualNativeAdjointPathLipschitz851
open ActualNativeAdditiveAxialCurl851 ActualNativeLocalGapRow851
open ActualNativeNonabelianPathStokes948 (transport)
open ActualNativeFaceSelectorBall851 hiding Site
open ActualStoredFaceSelectorPrice851 (anchor)
open OccupiedCover (parent distance_le distance_self distance_symm distance_add distance_reverse)
variable {l m : ℕ} [NeZero l] [NeZero m] {o : Index}
    {x y : Site (l*m)} {i j : Fin 4}

open ActualNativeSignedRootedPredictor851 ActualNativeCanonicalLiftPath851
variable {z : Site m}

theorem project (odd : l = 2*(l/2)+1) {v : Index}
    (e : torusShift (anchor (root l z)) v = anchor x)
    (h : ∀ i, |v i| ≤ ((l/2:ℕ):ℤ)) : cell l m (center l) x = z := by
  apply Guarded.anchor_injective
  funext i
  have s : (0:ℤ) < l := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne l)
  have d := abs_le.mp (h i)
  have t : 0 ≤ v i + center l i := by unfold center; omega
  have u : v i + center l i < l := by unfold center; omega
  have q : ((((anchor x i).val : ℤ) + center l i:ℤ) : ZMod (l*m)) =
      ((v i + center l i + (l:ℤ)*(anchor z i).val : ℤ) : ZMod (l*m)) := by
    simp only [Int.cast_add,Int.cast_natCast,ZMod.natCast_zmod_val,← e,torusShift,root_at]
    abel
  rw [cell_at,parent,OccupiedCover.quotient_mod q,Int.add_mul_ediv_left _ _ s.ne',
    Int.ediv_eq_zero_of_lt t u,zero_add,Int.cast_natCast,ZMod.natCast_zmod_val]

theorem nearest (odd : l = 2*(l/2)+1) (x : Site (l*m)) (z : Site m) :
    nativeSupDist (anchor (root l z)) (anchor x) ≤ l/2 ↔ cell l m (center l) x = z := by
  constructor
  · intro h
    obtain ⟨v,e,hv⟩ := nativeSupSpec (anchor (root l z)) (anchor x)
    exact project odd e (fun i => (hv i).trans (Int.ofNat_le.mpr h))
  rintro rfl
  exact root_distance odd x

theorem root_cell (odd : l = 2*(l/2)+1) (z : Site m) :
    cell l m (center l) (root l z) = z :=
  (nearest odd _ _).mp (by rw [distance_self]; exact Nat.zero_le _)

end
end XuGap.AxialCopies
#print axioms XuGap.AxialCopies.project
#print axioms XuGap.AxialCopies.nearest
#print axioms XuGap.AxialCopies.root_cell
