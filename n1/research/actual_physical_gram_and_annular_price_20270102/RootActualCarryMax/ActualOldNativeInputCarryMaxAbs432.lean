import ActualOldNativeScheduledAffectedRowCaps432
import OriginalActualLocalOwnerClosureRawSeed851
namespace Step17Source.Occupied.Marked
open XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualSixPhysicalRows851 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualNativeReserveFromCarry851 XuGap.ActualPhysicalRowsBuild851
open scoped Matrix BigOperators
noncomputable section
variable {F B C K:Type}[Fintype F][Fintype B][Fintype C][Fintype K][DecidableEq F][DecidableEq C]
  {n m:ℕ}[NeZero n][NeZero m]
/-- The actual original two coarse components are disjoint cases.
The original carry is bounded by the max, not the sum, of the
two row constants. The exact same normalized selector is used. -/
theorem actualOldNativeInputCarryMaxAbs432 (X:Input (F:=F) (B:=B) (C:=C) (K:=K) (n:=n) (m:=m))
    (H:ℝ)(hH:0≤H)(ht:0≤X.tc)
    (hRow:∀q:C,∀a:Fin 3,∑p:C×Fin 3,|X.ellc (q,a) p| * Real.exp (X.dc q p.1/X.rsel)≤H):
    ∀q:CC C,|carry X.eval q|≤carryCap X H*X.tc:=by
  intro q
  by_cases hq:q.2.1=0
  · have h:=actualOldNativeInputCarryFirstAbs432 X ht q.1 q.2.2
    have he:(q.1,0,q.2.2)=q:=by rcases q with ⟨q,i,c⟩;simp_all
    rw [he] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ht)
  · by_cases hm:X.eval.maskc q.1=true
    · have hmask:=(hm)
      have hb:=retainedCurvatureRow X.tc X.rsel H ht X.coarseGroup X.dc X.ellc q.1 q.2.2 hmask (hRow q.1 q.2.2)
      have he:carry X.eval q=X.ellc.mulVec (fun p=>curvature (X.coarseGroup p.1) p.2) (q.1,q.2.2):=by
        simp only [carry,coarseCarry,if_neg hq,if_pos hm,Input.eval,physicalRows]
        change retained X.tc X.rsel X.dc (fun q=>chord (XuGap.ActualU1GaugeAdmissionU01.plaquetteGroup X.V (X.cx q) (X.cμ q) (X.cν q))) q.1=true at hmask
        rw [if_pos hmask]
        rfl
      rw [he]
      rw [mul_comm X.tc H] at hb
      exact hb.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) ht)
    · have hf:X.eval.maskc q.1=false:=by cases he:X.eval.maskc q.1 <;> simp_all
      have he:carry X.eval q=0:=by simp only [carry,coarseCarry,if_neg hq,hf];rfl
      rw [he,abs_zero]
      exact mul_nonneg (carryCapNonneg X H) ht
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeInputCarryMaxAbs432
