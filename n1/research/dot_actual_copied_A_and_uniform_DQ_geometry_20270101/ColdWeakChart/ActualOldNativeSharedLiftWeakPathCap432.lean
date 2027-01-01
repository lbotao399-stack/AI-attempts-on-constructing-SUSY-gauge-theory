import ActualOldNativeAllChannelCanonicalSelectedRows432
import ActualOldNativeSharedLiftStageRadius432

/-! Literal actual shared lift coordinate bound P gives each actual ordered
root and pair path length ≤L+8P before the physical period. This is the same
K for copied DQ weak comparison and raw mask, with the actual axial line L. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851
open scoped BigOperators
noncomputable section
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {L J:ℕ}
theorem actualOldNativeSharedLiftWeakPathCap432
    (T:ActualFirstSharedProtectedSiteTable432 N M L J (I:=I))(P:ℕ)
    (hP:∀x i,|T.lift x i|≤(P:ℤ)):
    L≤L+8*P ∧
      (∀i j o,(actualOrderedLiftRoute o (T.lift j-T.lift i)).length≤L+8*P) ∧
      (∀i o,(actualOrderedLiftRoute o (T.lift i)).length≤L+8*P):=by
  refine ⟨by omega,?_,?_⟩
  · intro i j o
    rw [actualOldOrderedLiftRouteLenEq432,canonicalRoute_length]
    calc
      _≤∑k:Fin 4,2*P:=Finset.sum_le_sum (fun k _=>by
        have hi:=abs_le.mp (hP i k);have hj:=abs_le.mp (hP j k)
        have hh:|(T.lift j-T.lift i) k|≤(2:ℤ)*P:=by
          change |T.lift j k-T.lift i k|≤(2:ℤ)*P
          exact abs_le.mpr ⟨by linarith,by linarith⟩
        rw [←Int.natCast_natAbs] at hh
        exact_mod_cast hh)
      _≤L+8*P:=by simp;omega
  · intro i o
    rw [actualOldOrderedLiftRouteLenEq432,canonicalRoute_length]
    calc
      _≤∑k:Fin 4,P:=Finset.sum_le_sum (fun k _=>by
        have hh:=hP i k
        rw [←Int.natCast_natAbs] at hh
        exact_mod_cast hh)
      _≤L+8*P:=by simp;omega
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeSharedLiftWeakPathCap432
