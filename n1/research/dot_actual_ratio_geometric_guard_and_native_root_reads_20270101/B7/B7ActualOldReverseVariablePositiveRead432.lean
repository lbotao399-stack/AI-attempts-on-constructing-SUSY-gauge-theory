import ActualCompleteRepairTreeLiftSeamSource
import ActualOldReverseUniformLocalRepairRecordBound432

/-! Positive variable envelope of the literal original
auxiliary repair read and retained reverse outer read.
The observer majorant varies with the same actual complete
tag/ξ/frame realization, so no supremum or normalized
sub-stratum is introduced. Exact original positive weights.
Source-only. -/
namespace XuGap.ActualCompleteRepairTreeLiftSeamSource
open XuGap
open XuGap.ActualFiniteSU2OverlapU01 (SU2 Site Link Config gaugeHaar)
open XuGap.ActualSU2HaarU01 (haar)
open XuGap.ActualRepairInstructionJoint948 XuGap.ActualRepairInstructionCycleWeight948
open XuGap.ActualStationaryCompleteRawRead944
open XuGap.ActualStationaryCompleteRepairSigned944
open XuGap.ActualStationaryCompleteRepairRead944
open MeasureTheory
open scoped BigOperators
noncomputable section

variable {C Aux G X:Type*}[Fintype C][DecidableEq C]
  [Fintype Aux][DecidableEq Aux][Fintype G][Fintype X]
variable (len:C→ℕ)
local notation "Obs"=>AuxObserver (Aux:=Aux)(G:=G)(X:=X) len
local notation "Price"=>Colours len→(Aux→G)→(X→SU2)→(X→ℝ)→ℝ

/-- Same original finite color/mark sum and the same
nested Haar/priority integrals; replace only the integrand
by its actual nonnegative variable price. -/
def actualOldRepairAuxPositivePriceRead432(P:Price):ℝ:=
  ∑c:Colours len,∑a:Aux→G,colourWeight len c*markWeight a*
    (∫ g:X→SU2,∫ t:X→ℝ,P c a g t ∂(Measure.pi fun _ :X=>priorities)
      ∂(Measure.pi fun _ :X=>haar))

variable (F:Obs)(P:Price)
variable (hCW:∀c:Colours len,0≤colourWeight len c)
variable (hMW:∀a:Aux→G,0≤markWeight a)
variable (hDom:∀c a g t,‖F c a g t‖≤P c a g t)
variable (hFInner:∀c a g,Integrable (F c a g) (Measure.pi fun _ :X=>priorities))
variable (hFOuter:∀c a,Integrable (fun g=>∫t:X→ℝ,F c a g t
  ∂(Measure.pi fun _ :X=>priorities)) (Measure.pi fun _ :X=>haar))
variable (hPInner:∀c a g,Integrable (P c a g) (Measure.pi fun _ :X=>priorities))
variable (hPOuter:∀c a,Integrable (fun g=>∫t:X→ℝ,P c a g t
  ∂(Measure.pi fun _ :X=>priorities)) (Measure.pi fun _ :X=>haar))

theorem actualOldRepairAuxVariableNormBound432:
    ‖repairAuxRead len F‖≤actualOldRepairAuxPositivePriceRead432 len P:=by
  have hi(c:Colours len)(a:Aux→G)(g:X→SU2):
      ‖∫t:X→ℝ,F c a g t ∂(Measure.pi fun _ :X=>priorities)‖≤
        ∫t:X→ℝ,P c a g t ∂(Measure.pi fun _ :X=>priorities):=
    (norm_integral_le_integral_norm _).trans
      (integral_mono (hFInner c a g).norm (hPInner c a g) (hDom c a g))
  have ho(c:Colours len)(a:Aux→G):
      ‖∫g:X→SU2,∫t:X→ℝ,F c a g t ∂(Measure.pi fun _ :X=>priorities)
        ∂(Measure.pi fun _ :X=>haar)‖≤
      ∫g:X→SU2,∫t:X→ℝ,P c a g t ∂(Measure.pi fun _ :X=>priorities)
        ∂(Measure.pi fun _ :X=>haar):=
    (norm_integral_le_integral_norm _).trans
      (integral_mono (hFOuter c a).norm (hPOuter c a) (hi c a))
  unfold repairAuxRead actualOldRepairAuxPositivePriceRead432
  refine (norm_sum_le _ _).trans ?_
  apply Finset.sum_le_sum
  intro c _
  refine (norm_sum_le _ _).trans ?_
  apply Finset.sum_le_sum
  intro a _
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hCW c),abs_of_nonneg (hMW a)]
  simpa [mul_assoc] using mul_le_mul_of_nonneg_left (ho c a) (mul_nonneg (hCW c) (hMW a))

section ReverseOuter
variable {n m:ℕ}{S O:Type*}{A B T I J:Type*}
  [Fintype A][Nonempty A][Fintype B][Nonempty B]
  [Fintype T][Fintype I][Fintype J]
variable {p:Site m→Prop}{r:Link m→Prop}{q:Site m→Prop}
  [DecidablePred p][DecidablePred r][DecidablePred q]
variable (U:S→Config n)(treeW:Site m→T→ℝ)
variable (treeUnit:∀s,∑t:T,treeW s t=1)(treePositive:∀s t,0≤treeW s t)
variable (out:S→OriginalWholeTag944 m A B (Site m→T)→((I⊕J)→SU2)→O)
variable (Adm:(O→ℂ)→Prop)
variable (integral:∀x F,Adm F→∀tag,
  Integrable (fun V:(I⊕J)→SU2=>F (out x tag V))
    (Measure.pi fun _ :(I⊕J)=>gaugeHaar))
variable (x:S)
local notation "D"=>actualOldReverseUniformOuterRawStep432 U treeW treeUnit out Adm integral
variable (R:RepairTreeRecord (Aux:=Aux)(G:=G)(X:=X) D x p r q len)
variable (P0:({s:Site m//p s}→A)→({e:Link m//r e}→B)→
  ({s:Site m//q s}→T)→(I→SU2)→ℝ)
/-- P0 is the true actual positive auxiliary integral of the
variable per-branch scalar envelope, not a sup over tags. -/
variable (hPNonneg:∀i j k V,0≤P0 i j k V)
variable (hLocalNorm:∀i j k V,‖repairAuxRead len (R.localF i j k V)‖≤P0 i j k V)
variable (hLocalInt:∀i j k,Integrable (fun V:I→SU2=>repairAuxRead len (R.localF i j k V))
  (Measure.pi fun _ :I=>gaugeHaar))
variable (hPInt:∀i j k,Integrable (P0 i j k) (Measure.pi fun _ :I=>gaugeHaar))
variable (hBNonneg:∀i e b,0≤R.bLocal i e b)
variable (hTNonneg:∀s t,0≤R.treeW s t)

def actualOldRetainedReversePositiveRead432:ℝ:=
  ∑i:({z:Site m//p z}→A),∑j:({e:Link m//r e}→B),
    ∑k:({z:Site m//q z}→T),
      (∫V:I→SU2,P0 i j k V ∂(Measure.pi fun _ :I=>gaugeHaar))*
      (∏z:{z:Site m//p z},D.s x (D.U x) z (i z))*
      (∏e:{e:Link m//r e},R.bLocal i e (j e))*
      (∏z:{z:Site m//q z},R.treeW z (k z))

theorem actualOldRetainedReverseVariableNormBound432:
    ‖R.read‖≤actualOldRetainedReversePositiveRead432 len U treeW treeUnit out Adm integral x R P0:=by
  rw [R.read_eq_local (by norm_num)]
  simp only [actualOldFrozenHaarRosterDensityZero432,Complex.ofReal_one,mul_one]
  unfold actualOldRetainedReversePositiveRead432
  refine (norm_sum_le _ _).trans ?_
  apply Finset.sum_le_sum;intro i _
  refine (norm_sum_le _ _).trans ?_
  apply Finset.sum_le_sum;intro j _
  refine (norm_sum_le _ _).trans ?_
  apply Finset.sum_le_sum;intro k _
  have hI:‖∫V:I→SU2,repairAuxRead len (R.localF i j k V)
      ∂(Measure.pi fun _ :I=>gaugeHaar)‖≤
      ∫V:I→SU2,P0 i j k V ∂(Measure.pi fun _ :I=>gaugeHaar):=
    (norm_integral_le_integral_norm _).trans
      (integral_mono (hLocalInt i j k).norm (hPInt i j k) (hLocalNorm i j k))
  have hs:∀z:{z:Site m//p z},0≤D.s x (D.U x) z (i z):=
    fun z=>actualOldUniformReferenceNonneg432 A (i z)
  simp only [norm_mul,norm_prod,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (hs _),abs_of_nonneg (hBNonneg _ _ _),abs_of_nonneg (hTNonneg _ _)]
  gcongr
  all_goals first | exact hI | positivity

end ReverseOuter
end
end XuGap.ActualCompleteRepairTreeLiftSeamSource
