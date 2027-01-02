import ActualCorrectedFreshShortRadialGermJan02
import ActualCrossPrimaryShortRowsGeometryJan02
import ActualOldCopiedDFFieldReadAgreement432
import ActualOldNativeSameBorelSelectedDQReadLocal432
import B7ActualOldAnalyticPairedRawEnergy432

/-! Exact original live radial row replay on physical supports.
The local numerical DF / DQ and unmasked copied pull premises
are individual original reads, not equality of whole A or
whole old raw energy. The radial mean uses its own mean. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
open XuGap.ActualSixPhysicalRows851 XuGap.ActualEnergyOccurrence851
open scoped BigOperators Matrix
noncomputable section
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "H"=>ActualFirstSignedChannel432
local notation "F"=>RegisteredFace N.val
local notation "B"=>RegisteredBond M.val
local notation "RR"=>ActualOldAllChannelInputRow432 N M
local notation "Col"=>Link N.val×Fin 3
variable {I J:Type*}[Fintype I][Fintype J][DecidableEq I][DecidableEq J]
variable (A:ActualOrdinaryHeldPhysicalCoordinates N I RR)
variable (A':ActualOrdinaryHeldPhysicalCoordinates N J RR)
variable (R R':XuGap.Sprint19.Rows Col RR)

theorem actualCrossRadialCurrentAtJan02(ell ell':Col→ℝ)(s:ℝ)
    (h:H)(p:InputRow F B)(Q:Finset Col)
    (hf:R.f (h,p)=R'.f (h,p))
    (hL:∀q∈Q,R.L (h,p) q=R'.L (h,p) q)
    (hz:∀q∉Q,R.L (h,p) q=0∧R'.L (h,p) q=0)
    (he:∀q∈Q,ell q=ell' q):
    actualCorrectedRadialShortCurrentJan02 R ell s h p=
      actualCorrectedRadialShortCurrentJan02 R' ell' s h p:=by
  unfold actualCorrectedRadialShortCurrentJan02
  rw [hf]
  congr 1
  apply Finset.sum_congr rfl
  intro q _
  by_cases hq:q∈Q
  · rw [hL q hq,he q hq]
  · simp [(hz q hq).1,(hz q hq).2]

theorem actualCrossRadialMeanAtJan02(h:H)(p:InputRow F B)(Q:Finset Col)
    (hf:R.f (h,p)=R'.f (h,p))
    (hL:∀q∈Q,R.L (h,p) q=R'.L (h,p) q)
    (hz:∀q∉Q,R.L (h,p) q=0∧R'.L (h,p) q=0)
    (hm:∀q∈Q,actualHeldCoordinate A.w R 0 (fun _=>0) q=
      actualHeldCoordinate A'.w R' 0 (fun _=>0) q):
    actualCorrectedRadialShortMeanJan02 A R h p=
      actualCorrectedRadialShortMeanJan02 A' R' h p:=by
  unfold actualCorrectedRadialShortMeanJan02
  rw [hf]
  congr 1
  apply Finset.sum_congr rfl
  intro q _
  by_cases hq:q∈Q
  · rw [hL q hq,hm q hq]
  · simp [(hz q hq).1,(hz q hq).2]

end

section Grouped
variable {F B C K H:Type}[Fintype F][Fintype B][Fintype C][Fintype K]
  [Fintype H][DecidableEq C]
variable (D D':H→ActualSixPhysicalRows851.Rows F B C K)(w:H→ℝ)
variable (sel sel':H→InputRow F B→Bool)
variable (cur cur' mean mean':H→InputRow F B→ℝ)

/-- Fine and noise parent subtraction retains its actual ordered
selected affine children. Equality of a raw row alone is not
equality of the grouped short exponent. -/
theorem actualCrossPairedFineEnergyJan02(h:H)(p:F)
    (hx:actualOldAnalyticRawValue432 (D h) (.inl p)=
      actualOldAnalyticRawValue432 (D' h) (.inl p))
    (hs:∀i:Fin 2,∀c:Fin 3,sel h (.inl (p,i,c))=sel' h (.inl (p,i,c)))
    (hc:∀i:Fin 2,∀c:Fin 3,sel h (.inl (p,i,c))=true→
      cur h (.inl (p,i,c))=cur' h (.inl (p,i,c))):
    actualOldAnalyticPairedRawEnergy432 D w sel cur h (.inl p)=
      actualOldAnalyticPairedRawEnergy432 D' w sel' cur' h (.inl p):=by
  simp only [actualOldAnalyticPairedRawEnergy432,hx]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro c _
  unfold actualOldAffineNegValue432
  rw [←hs i c]
  by_cases ht:sel h (.inl (p,i,c))=true
  · simp [ht,hc i c ht]
  · simp [ht]

theorem actualCrossPairedNoiseEnergyJan02(h:H)(b:B)
    (hx:actualOldAnalyticRawValue432 (D h) (.inr (.inl b))=
      actualOldAnalyticRawValue432 (D' h) (.inr (.inl b)))
    (hs:∀c:Fin 3,sel h (.inr (b,c))=sel' h (.inr (b,c)))
    (hc:∀c:Fin 3,sel h (.inr (b,c))=true→
      cur h (.inr (b,c))=cur' h (.inr (b,c))):
    actualOldAnalyticPairedRawEnergy432 D w sel cur h (.inr (.inl b))=
      actualOldAnalyticPairedRawEnergy432 D' w sel' cur' h (.inr (.inl b)):=by
  simp only [actualOldAnalyticPairedRawEnergy432,hx]
  congr 1
  apply Finset.sum_congr rfl
  intro c _
  unfold actualOldAffineNegValue432
  rw [←hs c]
  by_cases ht:sel h (.inr (b,c))=true
  · simp [ht,hc c ht]
  · simp [ht]

theorem actualCrossMeanEnergyJan02(h:H)(a:InputRow F B)
    (hs:sel h a=sel' h a)(hm:sel h a=true→mean h a=mean' h a):
    actualOldAnalyticMeanEnergy432 sel mean h a=
      actualOldAnalyticMeanEnergy432 sel' mean' h a:=by
  unfold actualOldAnalyticMeanEnergy432
  rw [←hs]
  by_cases ht:sel h a=true
  · simp [ht,hm ht]
  · simp [ht]
end
end Step17Source.Occupied.Marked
