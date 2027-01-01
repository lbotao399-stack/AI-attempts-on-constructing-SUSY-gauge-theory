import ActualOriginalPairOnlyPreSum432
import ActualOldLaterNextBasisEnvelope432

/-! Exact actual old principal singleton TWO physical letters
both contracted; comparison word empty and graph unit.
The true kept path label record and every negative test
remain. Only UNUSED open values can be set to zero in
that fixed term. Old input was raw with h-radius bound. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
open XuGap.ActualExteriorCoefficientRead851 XuGap.ActualRecordPathAssignments851
open XuGap.ActualPathMatrixWickRead851 XuGap.ActualWickGeneratedBase851 XuGap.ActualWickGeneratedBase851 XuGap.ActualWickPhysicalKey851
open scoped BigOperators
noncomputable section
variable {N M:ℕ+}{E S K Mark Chart:Type}{mult:E→ℕ}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable [LinearOrder (Slot N.val)][LinearOrder (SignedSlot (Slot N.val))]
variable [LinearOrder (SignedSlot (Slot M.val))][Fintype Mark][LinearOrder Mark]
local notation "Read" => OldPhysicalRead (N:=N)(M:=M)
variable (D:ActualOldStartupFlagGeometry432 (n:=N.val))
variable (R:ActualOldSelectedComponentRoster432 (N:=N)(M:=M) D E S mult)
variable (P:ActualOldMergedSelectedKRoster432 D K)
variable (O:ActualOldChronologicalInheritedOrder432 D R P)
variable (T:Chart→ActualOldChronologicalInheritedBank432 (N:=N)(E:=E)(S:=S)(K:=K)(Mark:=Mark)(mult:=mult))
variable (W0:ActualOldResolvedWick432 N M Read)(W:Chart→ActualOldResolvedWick432 N M Read)
variable (agree:Chart→Read→Prop)
variable (ho:∀z,ActualFinitePathReadAgreement432 (actualOldResolvedOpen432 N M W0).reads
    (actualOldResolvedOpen432 N M (W z)).reads (agree z))
variable (hc:∀z,ActualFinitePathReadAgreement432 (actualOldResolvedPair432 N M W0).reads
    (actualOldResolvedPair432 N M (W z)).reads (agree z))
local notation "OP" => (actualOldResolvedOpen432 N M W0).bank
local notation "CP" => (actualOldResolvedPair432 N M W0).bank
local notation "K0" => ActualSlots (Slot N.val)
local notation "Out" => SignedSlot (Slot M.val)
local notation "Basis" => Finset (SignedSlot (Slot N.val))
local instance (i:K0)(j:Out):Fintype (OP.Path i j):=OP.finite i j
local instance (i j:K0):Fintype (CP.Path i j):=CP.finite i j
variable (A C:Basis)
local notation "key" => actualOldLaterInheritedThreeListKey432 A C
local instance (i:Fin _):Fintype (OpenOccurrence key OP i):=by
  letI:∀out:Out,Fintype (OP.Path (key i) out):=fun out=>OP.finite (key i) out
  infer_instance


local instance (i:Fin _)(j:K0):Fintype (CP.Path (key i) j):=CP.finite (key i) j
local instance (i j:Fin _):Fintype (CP.Path (key i) (key j)):=CP.finite (key i) (key j)
local notation "Ass" => ActualOldLaterInheritedWickAssignment432 W0 A C

theorem actualOldPrincipalPairOnlyPrice432
    (h b:ℝ)(hh:0<h)(hb:0<b)
    (hA:A.card=2)(hC:C=∅)
    (old:Chart→ℂ)(p:ℝ)(hp:0≤p)(hOld:∀z,‖old z‖≤p/h^2)
    (wp:∀i j:K0,CP.Path i j→ℝ)
    (hwp:∀i j q,0≤wp i j q)
    (hPair:∀z i j q,‖(actualOldResolvedPair432 N M (W z)).bank.coef i j
      ((hc z).shape i j q)‖≤wp i j q)
    (hrow:∀i:K0,∑j:K0,∑q,wp i j q≤b)
    (chooseChart:Ass→Finset Out→Chart):
    (∑d∈(Finset.univ:Finset Ass).filter actualAssignmentNoOpen432,
      ∑out:Finset Out,
        let z:=chooseChart d out
        ‖(h:ℂ)^2*old z*actualOutputCoefficient out
          (actualPathAssignmentVector key (actualOldResolvedOpen432 N M (W z)).bank
            (actualOldResolvedPair432 N M (W z)).bank h
            (actualPhysicalAssignmentTransport432 key (ho z) (hc z) d))‖)≤
      p*(4*b/h^2):=by
  classical
  have hn:(actualOldThreeListWord ([]:List (OldRawIndex N.val))
      (A.sort (·≤·)) (C.sort (·≤·))).length=2:=by
    simp [actualOldThreeListWord,hA,hC]
  have hrow':∀i,∑j,∑q:CP.Path (key i) (key j),wp (key i) (key j) q≤b:=by
    intro i
    exact (actualFullTargetRestrictedSum key (fun i j q=>wp (key i) j q)
      (fun i j q=>hwp (key i) j q) i).trans (hrow (key i))
  have hPa:=actualGeneratedPairOnlyChartPreSum_bound432
    (fun z=>actualPhysicalOpenPullCoeff432 key (ho z))
    (fun z=>actualPhysicalPairPullCoeff432 key (hc z))
    (fun _ q=>q.1) (fun i j q=>wp (key i) (key j) q) h b hh hb
    (fun i j q=>hwp (key i) (key j) q)
    (fun z i j q=>hPair z (key i) (key j) q) hrow' chooseChart
  calc
    _≤p*(∑d∈(Finset.univ:Finset Ass).filter actualAssignmentNoOpen432,
      ∑out:Finset Out,‖generatedActualPayload
        (actualPhysicalOpenPullCoeff432 key (ho (chooseChart d out)))
        (actualPhysicalPairPullCoeff432 key (hc (chooseChart d out)))
        (fun _ q=>q.1) h out d‖):=by
      simp_rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro d hd
      apply Finset.sum_le_sum
      intro out _
      let z:=chooseChart d out
      rw [←actualOldPulledVector_eq_transported432 key (ho z) (hc z) d h,
        actualChartGeneratedVector_coeff432,norm_mul,norm_mul,norm_pow,
        Complex.norm_real,Real.norm_eq_abs,abs_of_pos hh]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      calc
        _≤h^2*(p/h^2):=mul_le_mul_of_nonneg_left (hOld z) (sq_nonneg h)
        _=p:=by field_simp [hh.ne']
    _≤p*(2*(Real.sqrt b/h))^2:=by
      apply mul_le_mul_of_nonneg_left _ hp
      simpa [hn] using hPa
    _=_:=by
      rw [mul_pow,div_pow,Real.sq_sqrt hb.le]
      ring

end
end Step17Source.Occupied.Marked
