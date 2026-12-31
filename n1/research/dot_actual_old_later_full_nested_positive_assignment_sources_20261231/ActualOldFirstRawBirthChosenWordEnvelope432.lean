import ActualOldFirstRawBirthChosenWordWeight432
import ActualOldLaterNextBasisEnvelope432

/-! First actual microscopic birth, on precisely the same selected
complete word and structural assignment as its weight identity.
The scalar price includes physical hPhys, not hW=1. The common
per-output envelope is summed before any signed cancellation.
All possible same-label assignments may upper bound the actual
admitted mask; never used as the signed component read. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
open XuGap.ActualExteriorCoefficientRead851 XuGap.ActualRecordPathAssignments851
  XuGap.ActualPathMatrixWickRead851 XuGap.ActualWickGeneratedBase851 XuGap.ActualWickPhysicalKey851
open scoped BigOperators
noncomputable section
variable {N M:ℕ+}{k:ℕ}{Chart:Type}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable [LinearOrder (Slot N.val)][LinearOrder (SignedSlot (Slot N.val))]
variable [LinearOrder (SignedSlot (Slot M.val))]
local notation "Read" => OldPhysicalRead (N:=N)(M:=M)
variable (D:ActualOldStartupFlagGeometry432 (n:=N.val)){x:Site N.val}
variable {E S K:Type}{mult:E→ℕ}
variable (R:ActualOldSelectedComponentRoster432 (N:=N)(M:=M) D E S mult)
variable (B:ActualOldCompleteMarkedBranch432 (k:=k) D R (x:=x))
variable (T:ActualOldFinalMergedKBranchData432 (K:=K) D R)
variable (W0:ActualOldResolvedWick432 N M Read)
variable (W:Chart→ActualOldResolvedWick432 N M Read)
variable (agree:Chart→Read→Prop)
variable (ho:∀z,ActualFinitePathReadAgreement432 (actualOldResolvedOpen432 N M W0).reads
    (actualOldResolvedOpen432 N M (W z)).reads (agree z))
variable (hc:∀z,ActualFinitePathReadAgreement432 (actualOldResolvedPair432 N M W0).reads
    (actualOldResolvedPair432 N M (W z)).reads (agree z))
local notation "key" => actualOldCompleteMarkedKey432 D R B
local notation "OP" => (actualOldResolvedOpen432 N M W0).bank
local notation "CP" => (actualOldResolvedPair432 N M W0).bank
local notation "K0" => ActualSlots (Slot N.val)
local notation "Out" => SignedSlot (Slot M.val)
local instance (i:K0)(j:Out):Fintype (OP.Path i j):=OP.finite i j
local instance (i j:K0):Fintype (CP.Path i j):=CP.finite i j
local instance (i:Fin _):Fintype (OpenOccurrence key OP i):=by
  letI:∀out:Out,Fintype (OP.Path (key i) out):=fun out=>OP.finite (key i) out
  infer_instance
local instance : Fintype (ActualOldCompleteChosenAssignment432 D R B W0):=by
  unfold ActualOldCompleteChosenAssignment432 ActualPhysicalAssignment
  infer_instance

/-- Numerical mark/old/chosen whole word/divisor price of
the actual physical scalar, common in the actual selected chart.
The true raw+old+comparison length comes from key, not old basis
alone. -/
def actualOldFirstRawBirthChosenWordEnvelope432
    (h:ℝ)(scalarPrice:ℝ)(gPrice:Finset Out→ℝ)
    (wo:∀i:K0,∀j:Out,OP.Path i j→ℝ)(wp:∀i j:K0,CP.Path i j→ℝ)
    (d:ActualOldCompleteChosenAssignment432 D R B W0)(out:Finset Out):ℝ:=
  actualChartPostWickPerBasisEnvelope432 (fun i (p:OpenOccurrence key OP i)=>p.1)
    (fun i p=>wo (key i) p.1 p.2) (fun i j p=>wp (key i) (key j) p) h
    (h^((actualOldThreeListWord B.raw (B.oldBasis.sort (·≤·))
      (B.comparisonBasis.sort (·≤·))).length)*scalarPrice) gPrice d out

theorem actualOldFirstRawBirthChosenWordEnvelope_bound432
    (β hPhys t:ℝ)(hh:0<hPhys)(U:Chart→Config N.val)(α:Fin 2)
    (oldScalar:Chart→E→ℂ)(optionalScalar:Chart→S→ℂ)
    (baseK:Chart→K→OldInheritedExt432 N.val)
    (u:Chart→ActualOldDuhamelReadWord432 (Slot N.val) Read)
    (d0:Chart→ℂ)(V:Chart→OldInheritedExt432 M.val)
    (scalarPrice:ℝ)(gPrice:Finset Out→ℝ)
    (hScalar:∀z,‖actualOldFirstRawBirthChosenWordScalar432 D R B T β hPhys t (U z) α
      (oldScalar z) (optionalScalar z) (baseK z) (u z) (d0 z)‖≤scalarPrice)
    (hG:∀z A,‖actualOutputCoefficient A (V z)‖≤gPrice A)
    (wo:∀i:K0,∀j:Out,OP.Path i j→ℝ)(wp:∀i j:K0,CP.Path i j→ℝ)
    (hoo:∀z i j p,‖(actualOldResolvedOpen432 N M (W z)).bank.coef i j ((ho z).shape i j p)‖≤wo i j p)
    (hcp:∀z i j p,‖(actualOldResolvedPair432 N M (W z)).bank.coef i j ((hc z).shape i j p)‖≤wp i j p)
    (z:Chart)(d:ActualOldCompleteChosenAssignment432 D R B W0)(out:Finset Out):
    ‖actualOutputCoefficient out (actualOldFirstRawBirthChosenWordVector432 D R B T W0 (W z)
      (agree z) (ho z) (hc z) β hPhys t hPhys (U z) α (oldScalar z) (optionalScalar z)
      (baseK z) (u z) (d0 z) (V z) d)‖≤
      actualOldFirstRawBirthChosenWordEnvelope432 D R B W0 hPhys scalarPrice gPrice wo wp d out:=by
  classical
  let n:=(actualOldThreeListWord B.raw (B.oldBasis.sort (·≤·))
    (B.comparisonBasis.sort (·≤·))).length
  let scalar:=fun z:Chart=>(hPhys:ℂ)^n*
    actualOldFirstRawBirthChosenWordScalar432 D R B T β hPhys t (U z) α
      (oldScalar z) (optionalScalar z) (baseK z) (u z) (d0 z)
  have hs:∀z,‖scalar z‖≤hPhys^n*scalarPrice:=by
    intro z
    simp only [scalar,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hh]
    exact mul_le_mul_of_nonneg_left (hScalar z) (pow_nonneg hh.le _)
  unfold actualOldFirstRawBirthChosenWordVector432
  rw [←actualOldPulledVector_eq_transported432 key (ho z) (hc z) d hPhys]
  exact actualChartPostWickPerBasisEnvelope_bound432
    (fun z=>actualPhysicalOpenPullCoeff432 key (ho z))
    (fun z=>actualPhysicalPairPullCoeff432 key (hc z))
    (fun _ p=>p.1)
    (fun i p=>wo (key i) p.1 p.2) (fun i j p=>wp (key i) (key j) p) hPhys
    scalar V _ gPrice (fun z i p=>hoo z (key i) p.1 p.2)
    (fun z i j p=>hcp z (key i) (key j) p) hs hG z d out

theorem actualOldFirstRawBirthChosenWordEnvelope_mass432
    (h s b:ℝ)(hh:0<h)(hb:0<b)
    (scalarPrice:ℝ)(hs:0≤scalarPrice)(gPrice:Finset Out→ℝ)(hG:∀B,0≤gPrice B)
    (wo:∀i:K0,∀j:Out,OP.Path i j→ℝ)(wp:∀i j:K0,CP.Path i j→ℝ)
    (hwo:∀i j p,0≤wo i j p)(hwp:∀i j p,0≤wp i j p)
    (hopen:∀i,∑j:Out,∑p,wo i j p≤s)(hpair:∀i,∑j:K0,∑p,wp i j p≤b):
    (∑d:ActualOldCompleteChosenAssignment432 D R B W0,∑out:Finset Out,
      actualOldFirstRawBirthChosenWordEnvelope432 D R B W0 h scalarPrice gPrice wo wp d out)≤
      scalarPrice*(∑A:Finset Out,gPrice A)*(h*s+2*Real.sqrt b)^
        ((actualOldThreeListWord B.raw (B.oldBasis.sort (·≤·))
          (B.comparisonBasis.sort (·≤·))).length:=by
  classical
  have ho0:∀i,∑p:OpenOccurrence key OP i,wo (key i) p.1 p.2≤s:=by
    intro i
    rw [Fintype.sum_sigma]
    exact hopen (key i)
  have hc0:∀i,∑j,∑p:CP.Path (key i) (key j),wp (key i) (key j) p≤b:=by
    intro i
    exact (actualFullTargetRestrictedSum key (fun i j p=>wp (key i) j p)
      (fun i j p=>hwp (key i) j p) i).trans (hpair (key i))
  have hm:=actualChartPostWickPerBasisEnvelope_mass432
    (fun i (p:OpenOccurrence key OP i)=>p.1)
    (fun i p=>wo (key i) p.1 p.2) (fun i j p=>wp (key i) (key j) p) h b s
    hh hb (fun i p=>hwo (key i) p.1 p.2) (fun i j p=>hwp (key i) (key j) p)
    ho0 hc0 (h^((actualOldThreeListWord B.raw (B.oldBasis.sort (·≤·))
        (B.comparisonBasis.sort (·≤·))).length)*scalarPrice) gPrice (by positivity) hG
  refine hm.trans_eq ?_
  have hv:h*(s+2*(Real.sqrt b/h))=h*s+2*Real.sqrt b:=by field_simp [ne_of_gt hh] <;> ring
  rw [←hv,mul_pow]
  ring

end
end Step17Source.Occupied.Marked
