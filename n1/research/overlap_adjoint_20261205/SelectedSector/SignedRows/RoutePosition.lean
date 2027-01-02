import GroupedPaths.ReadRoutes
import OriginalActualStoredFaceSelectorPrice851

/-! The native torus endpoint of a signed walk, with wraparound and backward steps computed on the actual stored coordinates. -/
namespace XuGap.SignedRows
noncomputable section
open scoped BigOperators
open GroupedPaths ActualFiniteSU2OverlapU01 ActualNativeSignedRootedPredictor851
  ActualNativePathEdit948 ActualNativeCanonicalLiftPath851 ActualNativeGroupedPathPrice851
  ActualCanonicalCovariantProduct851 ActualStoredFaceSelectorPrice851
open ActualNativeFaceSelectorBall851 hiding Site
variable {m : ℕ} [NeZero m]

theorem forward_one (r : Fin m) : (((r+1 : Fin m).val : ℕ) : ZMod m) =
    (r.val:ZMod m) + 1 := by
  rw [Fin.val_add, ZMod.natCast_mod, Nat.cast_add, Fin.val_one', ZMod.natCast_mod, Nat.cast_one]

theorem forward_site (x : Site m) (i j : Fin 4) :
    anchor (advance x i) j = anchor x j + if j = i then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [anchor, advance, forward_one]

theorem step_site (x : Site m) (s : Step) (j : Fin 4) :
    anchor (stepEnd x s) j = anchor x j + (signedNet [s] j : ZMod m) := by
  rcases s with i|i
  · rw [stepEnd, forward_site]
    by_cases e : i = j <;> simp [signedNet,e,Ne.symm]
  · have a := forward_site (retreat x i) i j
    rw [advance_retreat] at a
    rw [stepEnd, ← sub_eq_iff_eq_add.mpr a]
    by_cases e : i = j <;> simp [signedNet,e,Ne.symm,sub_eq_add_neg]

theorem route_site (x : Site m) (p : List Step) :
    torusShift (anchor x) (signedNet p) = anchor (endSigned x p) := by
  funext j
  induction p generalizing x with
  | nil => simp [endSigned, torusShift, signedNet]
  | cons s p ih =>
    rw [endSigned, ← ih, torusShift, torusShift, step_site, add_assoc, ← Int.cast_add]
    exact congrArg (fun z : ℤ => anchor x j + (z:ZMod m)) (signedNet_append [s] p j)

theorem composed_site (x : Site m) (z w : LiftVector) :
    endSigned x (canonicalRoute (z+w)) =
      endSigned (endSigned x (canonicalRoute z)) (canonicalRoute w) := by
  apply anchorInjective
  rw [← endSigned_append, ← route_site, ← route_site]
  exact congrArg (torusShift (anchor x)) (funext fun j => by
    rw [signedNet_append, canonicalRoute_net, canonicalRoute_net, canonicalRoute_net]; rfl)

end
end XuGap.SignedRows
#print axioms XuGap.SignedRows.forward_one
#print axioms XuGap.SignedRows.forward_site
#print axioms XuGap.SignedRows.step_site
#print axioms XuGap.SignedRows.route_site
#print axioms XuGap.SignedRows.composed_site
