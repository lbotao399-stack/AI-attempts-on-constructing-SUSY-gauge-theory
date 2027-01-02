import ActualIntrinsicCanonicalClassLiftMeanJan02
import ActualMandatoryAffineReplayJan02
import ActualOldReverseHeldWeightedAffineOwnerValues432

/-! Actual original mandatory weighted affine current AND
mean on the two actual physical selected charts. The
complete original geometric potential pays all active
coordinates of ONE selected row; no outside row equality.
Inactive coordinates multiply literal zero. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualSixPhysicalRows851
open scoped BigOperators
noncomputable section
variable {N M:ℕ+}{I J:Type}[Fintype I][Fintype J][DecidableEq I][DecidableEq J]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "RR"=>ActualOldAllChannelInputRow432 N M
local notation "Col"=>Link N.val×Fin 3
variable (A:ActualOrdinaryHeldPhysicalCoordinates N I RR)
variable (B:ActualOrdinaryHeldPhysicalCoordinates N J RR)
variable (j:B.used↪A.used)
variable (hloc:∀i,A.w.loc (j i).val=B.w.loc i.val)
variable (z:A.used→ℝ)(u:B.used→ℝ)(hZ:∀i,z (j i)=u i)(hy:A.y=B.y)
variable (h:ActualFirstSignedChannel432)(p:InputRow (RegisteredFace N.val) (RegisteredBond M.val))
variable (potential:Finset (Link N.val))
variable (hOutside:∀q:Col,q.1∉potential→A.rows.L (h,p) q=0∧B.rows.L (h,p) q=0)
variable (hAct:∀e∈potential,∀c:Fin 3,(e,c)∈Set.range A.w.loc↔(e,c)∈Set.range B.w.loc)
variable (hUsed:∀e∈potential,∀i:J,(B.w.loc i).1=e→i∈B.used)
variable (hL:∀q:Col,q.1∈potential→q∈Set.range B.w.loc→A.rows.L (h,p) q=B.rows.L (h,p) q)
variable (hMean:∀i:B.used,(B.w.loc i.val).1∈potential→A.w.mean A.rows (j i).val=B.w.mean B.rows i.val)
variable (hf:A.rows.f (h,p)=B.rows.f (h,p))

theorem actualIntrinsicMandatoryAffineCurrentClassReplayJan02:
    actualOldReverseHeldWeightedAffineCurrent432 A z h p=
      actualOldReverseHeldWeightedAffineCurrent432 B u h p:=by
  classical
  unfold actualOldReverseHeldWeightedAffineCurrent432
  rw [hf]
  congr 1
  apply Finset.sum_congr rfl
  rintro ⟨e,c⟩ _
  by_cases he:e∈potential
  · by_cases hc:(e,c)∈Set.range B.w.loc
    · rw [hL (e,c) he hc,
        actualIntrinsicHeldColorClassLiftReplayJan02 A B j hloc z u hZ hy e
          (hAct e he) (hUsed e he) (fun i hi=>hMean i (hi.symm ▸ he)) c]
    · have hc':(e,c)∉Set.range A.w.loc:=fun h0=>hc ((hAct e he c).mp h0)
      rw [actualHeldCoordinate,dif_neg (show ¬∃i,A.w.loc i=(e,c) from hc'),
        actualHeldCoordinate,dif_neg (show ¬∃i,B.w.loc i=(e,c) from hc),mul_zero,mul_zero]
  · rw [(hOutside (e,c) he).1,(hOutside (e,c) he).2,zero_mul,zero_mul]

/-- Same original mean with standardized displacement zero,
not zeroing frozen row offset f. Exact same local physical
L/mean receiver; weight is already in L and f. -/
theorem actualIntrinsicMandatoryAffineMeanClassReplayJan02:
    actualOldReverseHeldWeightedAffineMean432 A h p=
      actualOldReverseHeldWeightedAffineMean432 B h p:=by
  classical
  unfold actualOldReverseHeldWeightedAffineMean432
  rw [hf]
  congr 1
  apply Finset.sum_congr rfl
  rintro ⟨e,c⟩ _
  by_cases he:e∈potential
  · by_cases hc:(e,c)∈Set.range B.w.loc
    · obtain ⟨k,hk⟩:=hc
      let b:B.used:=⟨k,hUsed e he k (congrArg Prod.fst hk)⟩
      have hloc0:A.w.loc (j b).val=(e,c):=(hloc b).trans hk
      rw [hL (e,c) he ⟨b.val,hk⟩,←hloc0,actualHeldCoordinate_at]
      rw [hloc b,actualHeldCoordinate_at]
      simp only [zero_mul,add_zero]
      exact congrArg (fun t=>B.rows.L (h,p) (B.w.loc b.val)*t)
        (hMean b ((congrArg Prod.fst hk).symm ▸ he))
    · have hc':(e,c)∉Set.range A.w.loc:=fun h0=>hc ((hAct e he c).mp h0)
      rw [actualHeldCoordinate,dif_neg (show ¬∃i,A.w.loc i=(e,c) from hc'),
        actualHeldCoordinate,dif_neg (show ¬∃i,B.w.loc i=(e,c) from hc),mul_zero,mul_zero]
  · rw [(hOutside (e,c) he).1,(hOutside (e,c) he).2,zero_mul,zero_mul]
end
end Step17Source.Occupied.Marked
