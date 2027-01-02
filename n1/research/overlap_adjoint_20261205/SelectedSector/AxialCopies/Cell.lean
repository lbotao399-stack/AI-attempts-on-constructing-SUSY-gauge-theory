import AxialCopies.Grid
import Guarded.Cell
import SignedRows.RoutePosition

/-! A positive crossing is the last remainder in the actual translated block. The integer carry formula also covers one-site cells and negative shifts. -/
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

def cell (l m : ℕ) [NeZero l] [NeZero m] (o : Index) (x : Site (l*m)) :=
  site (parent l m o (anchor x))

def crosses (l m : ℕ) (o : Index) (x : Site (l*m)) (i : Fin 4) :=
  (Guarded.offset l m o (anchor x) i).val + 1 = l

instance crossesDecidable (l m : ℕ) (o : Index) (x : Site (l*m)) (i : Fin 4) :
    Decidable (crosses l m o x i) := by unfold crosses; infer_instance

theorem cell_at (x : Site (l*m)) : anchor (cell l m o x) = parent l m o (anchor x) := grid _

theorem carry (l : ℕ) [NeZero l] (v : ℤ) :
    (v+1)/(l:ℤ) = v/l + if v % (l:ℤ)+1 = l then 1 else 0 := by
  have h : (0:ℤ) < l := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne l)
  have a := Int.emod_nonneg v h.ne'
  have b := Int.emod_lt_of_pos v h
  have c := Int.emod_add_mul_ediv v l
  have e : v+1 = (v % (l:ℤ) + 1) + l*(v/l) := by omega
  rw [e,Int.add_mul_ediv_left _ _ h.ne']
  split
  · next g => rw [g,Int.ediv_self h.ne',add_comm]
  · rw [Int.ediv_eq_zero_of_lt (by omega) (by omega),zero_add,add_zero]

omit [NeZero m] in
theorem last_offset :
    crosses l m o x i ↔ ((anchor x i).val+o i) % (l:ℤ)+1 = l := by
  have h : ((Guarded.offset l m o (anchor x) i).val : ℤ) =
      ((anchor x i).val+o i) % (l:ℤ) := by
    simpa [Guarded.offset] using ZMod.val_intCast (n := l) ((anchor x i).val+o i)
  unfold crosses
  omega

end
end XuGap.AxialCopies
#print axioms XuGap.AxialCopies.cell
#print axioms XuGap.AxialCopies.crosses
#print axioms XuGap.AxialCopies.crossesDecidable
#print axioms XuGap.AxialCopies.cell_at
#print axioms XuGap.AxialCopies.carry
#print axioms XuGap.AxialCopies.last_offset
