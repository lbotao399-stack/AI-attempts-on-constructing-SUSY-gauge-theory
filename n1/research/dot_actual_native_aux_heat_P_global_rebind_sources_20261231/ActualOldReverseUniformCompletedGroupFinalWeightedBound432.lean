import ActualOldReverseUniformLocalRepairRecordBound432
import ActualOldCompletedGroupActualFinalFlag432

/-! One actual original complete selected cs group on the
literal original reverse uniform tag/frozen Haar reference. The local callback is
the actual one-used source, hence per-basis price p*out
R0/h^card. This client keeps the final fixed output guard
outside current Used, and sums at the next true radius.
No separate probability or extra h/normalizer per output.
Native source-only. -/
namespace Step17Source.Occupied.Marked
open XuGap
open XuGap.ActualCompleteRepairTreeLiftSeamSource
open XuGap.ActualRepairInstructionJoint948 XuGap.ActualRepairInstructionCycleWeight948
open XuGap.ActualStationaryCompleteRawRead944 XuGap.ActualStationaryCompleteRepairSigned944
open XuGap.ActualStationaryCompleteRepairRead944
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualExteriorCoefficientRead851
open XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualOutputBadMagnitudeCoverage851
  XuGap.ActualGeneratedSeedGeometry851
open MeasureTheory
open scoped BigOperators
noncomputable section

variable {N:ℕ+}{Mark:Type}[Fintype Mark][LinearOrder Mark]
local instance : NeZero N.val:=⟨N.ne_zero⟩
variable [LinearOrder (SignedSlot (Slot N.val))]
local notation "Out" => SignedSlot (Slot N.val)
variable {n m:ℕ}{S O:Type*}
  {A B T I J:Type*}[Fintype A][Nonempty A][Fintype B][Nonempty B]
  [Fintype T][Fintype I][Fintype J]
variable {C Aux G X:Type*}[Fintype C][DecidableEq C][Fintype Aux][DecidableEq Aux]
  [Fintype G][Nonempty G][Fintype X]
variable {p:Site m→Prop}{r:Link m→Prop}{q:Site m→Prop}
  [DecidablePred p][DecidablePred r][DecidablePred q]
variable {Fi Bo Co Ke:Type}[Fintype Fi][Fintype Bo][Fintype Co][Fintype Ke]
  [DecidableEq Fi][DecidableEq Bo][DecidableEq Co]{nIn:ℕ}[NeZero nIn]

/-- Complete selected group final weighted value. The same
actual D, same held state, same genuine component support
and one registered local complete observer for each output;
the source provides a COMMON per-group bound from the true
one-cs integrated incident price (not the full all-cs sum).
Actual U-dependent likelihood and physical complex β
belong inside that actual local callback and common R0 once;
container y=0 denotes only frozen Haar. No forward raw ratio. Current fixed guard cannot enlarge the norm. -/
theorem actualOldReverseUniformGroupFinalWeightedBound432
    (U:S→Config n)(treeW:Site m→T→ℝ)
    (treeUnit:∀s,∑t:T,treeW s t=1)(treePositive:∀s t,0≤treeW s t)
    (out:S→OriginalWholeTag944 m A B (Site m→T)→((I⊕J)→SU2)→O)
    (Adm:(O→ℂ)→Prop)
    (integral:∀x F,Adm F→∀tag,
      Integrable (fun V:(I⊕J)→SU2=>F (out x tag V))
        (Measure.pi fun _ :(I⊕J)=>gaugeHaar))
    (x:S)(len:C→ℕ)(hl:∀c,cycleTotal (len c)≠0)
    (R:Finset Out→RepairTreeRecord (Aux:=Aux) (G:=G) (X:=X)
      (actualOldReverseUniformOuterRawStep432 U treeW treeUnit out Adm integral) x p r q len)
    (W:Input (n:=nIn)(m:=N.val)(F:=Fi)(B:=Bo)(C:=Co)(K:=Ke))
    (Y Dflag:Finset (NativeSite N.val))(I0:Finset Mark)
    (cs:List (Finset Mark×Finset Mark))(valid:actualOldValidSubsetChain432 I0 cs)
    (h ρnext R0:ℝ)(hh:0<h)(hρ:0≤ρnext)(hCarry:ρnext≤h)(hR0:0≤R0)
    (price:Finset Out→ℝ)(hPrice:∀out,0≤price out)
    (hLocalInt:∀out i j k V,AuxIntegrable len ((R out).localF i j k V))
    (hLocal:∀out i j k V c a g t,
       ‖(R out).localF i j k V c a g t‖≤price out*R0/h^out.card):
    let D:=actualOldReverseUniformOuterRawStep432 U treeW treeUnit out Adm integral
    (∑out:Finset Out,ρnext^out.card*
      ‖actualOutputCoefficient out
        (actualOldCompletedGroupActualFinalFlag432 D x len R W Y Dflag I0 cs valid).value‖)≤
      (∑out:Finset Out,price out)*R0:=by
  intro D
  classical
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro bOut _
  have hB:‖(R bOut).read‖≤price bOut*R0/h^bOut.card:=
    actualOldReverseUniformLocalRepairRecordBound432 U treeW treeUnit treePositive
      out Adm integral x len hl (R bOut) (hLocalInt bOut)
      (price bOut*R0/h^bOut.card)
      (div_nonneg (mul_nonneg (hPrice bOut) hR0) (pow_nonneg hh.le _)) (hLocal bOut)
  have hGuard:‖actualOutputCoefficient bOut
      (actualOldCompletedGroupActualFinalFlag432 D x len R W Y Dflag I0 cs valid).value‖≤
      ‖(R bOut).read‖:=by
    rw [actualOldCompletedGroupActualFinalFlag_coeff432]
    split <;> simp [norm_nonneg]
  calc
    _≤ρnext^bOut.card*‖(R bOut).read‖:=
      mul_le_mul_of_nonneg_left hGuard (pow_nonneg hρ _)
    _≤h^bOut.card*‖(R bOut).read‖:=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hρ hCarry _) (norm_nonneg _)
    _≤h^bOut.card*(price bOut*R0/h^bOut.card):=
      mul_le_mul_of_nonneg_left hB (pow_nonneg hh.le _)
    _=_:=by field_simp [hh.ne'];ring

end
end Step17Source.Occupied.Marked
