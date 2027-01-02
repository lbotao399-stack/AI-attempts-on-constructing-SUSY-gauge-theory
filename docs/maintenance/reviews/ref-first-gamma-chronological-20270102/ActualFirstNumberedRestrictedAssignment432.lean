import ActualFirstNumberedOldAndAssignment432
import ActualFirstRestrictedWickAllOutput432

/-! Literal first numbered raw/Old/comp branch, restricted to the
actual physically admitted assignments of a fixed local record.
Original source coefficient and h power occur once. -/
noncomputable section
namespace Step17Source.Occupied.Marked.OlderReferenceFirst
open Step17Source.Occupied.Marked Step17Source.Occupied.HardTwo
open OriginalActualThreeListArgumentMatrices948 OriginalActualCompletePathMatrix948
open XuGap.ActualExteriorCoefficientRead851 XuGap.ActualWickOrderedRecords851
 XuGap.ActualWickGeneratedBase851 XuGap.ActualRecordPathAssignments851 XuGap.ActualPathMatrixWickRead851
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open scoped BigOperators
variable {V f c:Type*}[DecidableEq V][Fintype f][LinearOrder f]
 [LinearOrder (SignedSlot f)][Fintype c][LinearOrder (SignedSlot c)]
variable (b:ActualFirstNumberedBranch432 V f)
variable (hr:((numberedBlockWord432 b.raw).map Prod.fst).Nodup)
 (ho:((numberedBlockWord432 b.old).map Prod.fst).Nodup)
 (hc:((numberedBlockWord432 b.comp).map Prod.fst).Nodup)
variable (O:PathMatrix (ActualSlots f) (SignedSlot c))
variable (C:PathMatrix (ActualSlots f) (ActualSlots f))
local notation "key"=>firstNumberedBranchKey432 b hr ho hc
local notation "len"=>(threeListKey ((numberedBlockWord432 b.raw).map Prod.fst)
 ((numberedBlockWord432 b.old).map Prod.fst) ((numberedBlockWord432 b.comp).map Prod.fst)).length
local instance (i:Fin len):Fintype (OpenOccurrence key O i):=by
  letI:∀j:SignedSlot c,Fintype (O.Path (key i) j):=fun j=>O.finite (key i) j
  infer_instance
local instance (i j:Fin len):Fintype (C.Path (key i) (key j)):=C.finite _ _
local notation "Assign" => ∀i,ActualWickPhysicalChoice key O C i

def firstNumberedRestrictedAssignmentRead432 (keep:Finset Assign)(h:ℝ)(out:Finset (SignedSlot c)):ℂ:=
  ∑d∈keep,firstNumberedAssignmentPayload432 b hr ho hc O C h out d

theorem firstNumberedRestrictedAssignmentAllTargets432 (keep:Finset Assign)(h s p:ℝ)
    (hh:0<h)(hp:0<p)(hs:0≤s)(hO:PathRow O s)(hC:PathRow C p)
    (hOw:∀i j q,1≤O.weight i j q)(hCw:∀i j q,1≤C.weight i j q):
    (∑out:Finset (SignedSlot c),‖firstNumberedRestrictedAssignmentRead432 b hr ho hc O C keep h out‖)≤
      ‖firstNumberedBranchScalar432 b‖*(h*(s+2*(Real.sqrt p/h)))^len:=by
  classical
  have hw:∀i,∑j:Fin len,∑q:C.Path (key i) (key j),pairWeight key C i (key j) q≤p:=by
    intro i
    have hsub:(∑j:Fin len,absPrice C (key i) (key j))≤∑j:ActualSlots f,absPrice C (key i) j:=by
      rw [←Finset.sum_image (fun _ _ _ _ he=>key.injective he)]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _=>by
        unfold absPrice
        exact Finset.sum_nonneg (fun q _=>mul_nonneg (norm_nonneg _) ((zero_le_one).trans (hCw (key i) j q))))
    change ∑j:Fin len,absPrice C (key i) (key j)≤p
    exact hsub.trans (hC (key i))
  have hm:=actualRestrictedFiniteBaseAllTargetsBound432 keep (openCoefficient key O)
      (fun i j=>pairCoefficient key C i (key j)) (fun _ q=>q.1) (openWeight key O)
      (fun i j=>pairWeight key C i (key j)) h p s hh hp
      (fun i q=>le_mul_of_one_le_right (norm_nonneg _) (hOw (key i) q.1 q.2))
      (fun i j q=>le_mul_of_one_le_right (norm_nonneg _) (hCw (key i) (key j) q))
      (fun i=>by rw [openWeightSum]; exact hO (key i)) hw
  have he:∀out,firstNumberedRestrictedAssignmentRead432 b hr ho hc O C keep h out=
      (h:ℂ)^len*firstNumberedBranchScalar432 b*
      actualRestrictedBaseRead432 keep (openCoefficient key O)
        (fun i j=>pairCoefficient key C i (key j)) (fun _ q=>q.1) h out:=by
    intro out
    unfold firstNumberedRestrictedAssignmentRead432 firstNumberedAssignmentPayload432 actualRestrictedBaseRead432
    rw [Finset.mul_sum]
  simp_rw [he,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hh]
  rw [←Finset.mul_sum]
  calc
    _≤h^len*‖firstNumberedBranchScalar432 b‖*(s+2*(Real.sqrt p/h))^len:=
      mul_le_mul_of_nonneg_left hm (by positivity)
    _=_:=by rw [mul_pow];ring

end Step17Source.Occupied.Marked.OlderReferenceFirst
#print axioms Step17Source.Occupied.Marked.OlderReferenceFirst.firstNumberedRestrictedAssignmentAllTargets432
