import TreePaths.Prefix

/-! A bounded displacement from a cell root is recovered exactly, including negative coordinates and paths crossing the period. No extra lower bound on the coarse period is needed. -/
namespace XuGap.TreePaths
noncomputable section
open scoped BigOperators

open ActualNativeSignedRootedPredictor851 ActualNativeCanonicalLiftPath851
open ActualNativeFaceSelectorBall851 (Index)
open List
variable {i j : Fin 4} {v w : Index} {a : List (Fin 4)} {p q : List Step}
open ActualFiniteSU2OverlapU01
open ActualNativeFaceSelectorBall851 (torusShift)
open ActualStoredFaceSelectorPrice851 (anchor)
open AxialCopies (source center cell root shift)
variable {l m : ℕ} [NeZero l] [NeZero m]
    {x y : Site (l*m)} {z : Site m} (σ : Site m → Equiv.Perm (Fin 4))

theorem unique (odd : l = 2*(l/2)+1)
    (e : torusShift (anchor (root l z)) v = anchor x)
    (h : ∀ i, |v i| ≤ ((l/2:ℕ):ℤ)) :
    cell l m (center l) x = z ∧ shift l m x = v := by
  have a := AxialCopies.project odd e h
  refine ⟨a,?_⟩
  have b := AxialCopies.decomposition x
  rw [a] at b
  funext i
  have eq := congrFun (e.trans b.symm) i
  change anchor (root l z) i + (v i : ZMod (l*m)) =
    anchor (root l z) i + (shift l m x i : ZMod (l*m)) at eq
  have dvd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp (add_left_cancel eq)
  apply sub_eq_zero.mp
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs dvd
  have s := abs_le.mp (AxialCopies.half_bound odd x i)
  have t := abs_le.mp (h i)
  have u := Nat.le_mul_of_pos_right l (Nat.pos_of_ne_zero (NeZero.ne m))
  omega

theorem origin (odd : l = 2*(l/2)+1) (z : Site m) :
    shift l m (root l z) = fun _ => 0 :=
  (unique (v:=fun _ => 0) (z:=z) (x:=root l z) odd (by funext i; simp [torusShift])
    (by intro i; rw [abs_zero]; positivity)).2

end
end XuGap.TreePaths
#print axioms XuGap.TreePaths.unique
#print axioms XuGap.TreePaths.origin
