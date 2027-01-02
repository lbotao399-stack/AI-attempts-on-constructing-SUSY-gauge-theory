import ActualOldNativeLiteralT0RawGeometry432
import ActualOldNativeSharedLiftStageRadius432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851
open scoped BigOperators
noncomputable section
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (order:Site M.val→FrameOrder)
local notation "T" => actualOldNativeLiteralT0432 step.L step.J hNM order 0
local notation "I" => ActualOldNativeT0Label432 step.L step.J
/- Literal original stage P=(J+3)L, K=L+8P. Every original root/pair
route and canonical preliminary path has the same deterministic K
bound, and the independent actual full straight line length L. -/
theorem actualOldNativeLiteralT0OwnerWeakRouteBounds432:
    let P:=actualOldNativeT0Radius432 step.L step.J
    let K:=step.L+8*P
    step.L≤K ∧ 4*step.L≤K ∧
      (∀i:I,(canonicalRoute ((T).lift i)).length≤K) ∧
      (∀i j o,(actualOrderedLiftRoute o ((T).lift j-(T).lift i)).length≤K)∧
      (∀i o,(actualOrderedLiftRoute o ((T).lift i)).length≤K):=by
  intro P K
  have hP:∀i:I,∀k:Fin 4,|(T).lift i k|≤(P:ℤ):=
    actualOldNativeT0LiftBounds432 step.L step.J
  have h0:step.L≤K:=by unfold K;omega
  have h4:4*step.L≤K:=by
    have hL:step.L≤P:=by unfold P actualOldNativeT0Radius432; nlinarith
    unfold K
    omega
  have hroot:∀i:I,∀o:FrameOrder,(actualOrderedLiftRoute o ((T).lift i)).length≤K:=by
    intro i o
    rw [actualOldOrderedLiftRouteLenEq432,canonicalRoute_length]
    calc
      _≤∑k:Fin 4,P:=Finset.sum_le_sum (fun k _=>by
        have hh:=hP i k
        rw [←Int.natCast_natAbs] at hh
        exact_mod_cast hh)
      _≤K:=by simp;unfold K;omega
  refine ⟨h0,h4,?_,?_,hroot⟩
  · intro i
    rw [←actualOldOrderedLiftRouteLenEq432 (Equiv.refl _) _]
    exact hroot i _
  · intro i j o
    rw [actualOldOrderedLiftRouteLenEq432,canonicalRoute_length]
    calc
      _≤∑k:Fin 4,2*P:=Finset.sum_le_sum (fun k _=>by
        have hi:=abs_le.mp (hP i k);have hj:=abs_le.mp (hP j k)
        have hh:|((T).lift j-(T).lift i) k|≤(2:ℤ)*P:=by
          change |(T).lift j k-(T).lift i k|≤(2:ℤ)*P
          exact abs_le.mpr ⟨by linarith,by linarith⟩
        rw [←Int.natCast_natAbs] at hh
        exact_mod_cast hh)
      _≤K:=by simp;unfold K;omega
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeLiteralT0OwnerWeakRouteBounds432
