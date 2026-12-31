import ActualOldLaterNextBasisEnvelope432

/-! Actual principal singleton high exterior degree. NO selected
comparison region or postgraph correction, literal unit and
one original exponent divisor. At this role the genuine
weighted relative slot bound r_L is retained rather than
discarded at a larger physical radius; degrees >=4 get the
actual r_L^4 gain before the physical parent count. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
open XuGap.ActualExteriorCoefficientRead851 XuGap.ActualRecordPathAssignments851
open XuGap.ActualPathMatrixWickRead851 XuGap.ActualWickGeneratedBase851 XuGap.ActualWickPhysicalKey851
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

local instance (A C:Basis):
    Fintype (ActualOldLaterInheritedWickAssignment432 W0 A C):=by
  let key:=actualOldLaterInheritedThreeListKey432 A C
  letI (i:Fin _):Fintype (OpenOccurrence key OP i):=by
    letI : ∀out:Out,Fintype (OP.Path (key i) out):=fun out=>OP.finite (key i) out
    infer_instance
  letI (i:Fin _)(j:K0):Fintype (CP.Path (key i) j):=CP.finite (key i) j
  unfold ActualOldLaterInheritedWickAssignment432 ActualPhysicalAssignment
  infer_instance

def actualOldPrincipalGraphOnePrice432 (B:Finset Out):ℝ:=if B=∅ then 1 else 0

theorem actualOldPrincipalHighBasisPrice432
    (h s b q:ℝ)(hh:0<h)(hb:0<b)(hs:0≤s)
    (hq:0≤q)(hq1:q≤1)(hRow:s+2*(Real.sqrt b/h)≤q)
    (p:Basis→ℝ)(hp:∀A,0≤p A)
    (wo:∀i:K0,∀j:Out,OP.Path i j→ℝ)(wp:∀i j:K0,CP.Path i j→ℝ)
    (hwo:∀i j p,0≤wo i j p)(hwp:∀i j p,0≤wp i j p)
    (hopen:∀i,∑j:Out,∑p,wo i j p≤s)(hpair:∀i,∑j:K0,∑p,wp i j p≤b):
    (∑A∈(Finset.univ:Finset Basis).filter (fun A=>4≤A.card),
      ∑d:ActualOldLaterInheritedWickAssignment432 W0 A ∅,∑out:Finset Out,
        actualOldLaterNextBasisEnvelope432 W0 A ∅ h
          (p A/h^A.card) 1 1 actualOldPrincipalGraphOnePrice432 wo wp d out)≤
      q^4*(∑A∈(Finset.univ:Finset Basis).filter (fun A=>4≤A.card),p A):=by
  classical
  have hG:∀B:Finset Out,0≤actualOldPrincipalGraphOnePrice432 B:=by
    intro B; unfold actualOldPrincipalGraphOnePrice432;split <;> positivity
  have hGsum:(∑B:Finset Out,actualOldPrincipalGraphOnePrice432 B)=1:=by
    simp [actualOldPrincipalGraphOnePrice432,Finset.sum_ite_eq']
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro A hA
  have hDeg:4≤A.card:=(Finset.mem_filter.mp hA).2
  have h:=actualOldLaterNextBasisEnvelope_mass432 W0 A ∅ h s b hh hb
    (p A/h^A.card) 1 1 (div_nonneg (hp A) (pow_nonneg hh.le _)) zero_le_one zero_le_one
    actualOldPrincipalGraphOnePrice432 hG wo wp hwo hwp hopen hpair
  simp only [hGsum,Finset.card_empty,add_zero,mul_one] at h
  have he:h*s+2*Real.sqrt b=h*(s+2*(Real.sqrt b/h)):=by field_simp [hh.ne'];ring
  rw [he,mul_pow] at h
  have hp0:h^A.card≠0:=pow_ne_zero _ hh.ne'
  have hr:0≤s+2*(Real.sqrt b/h):=by positivity
  refine h.trans ?_
  -- cancel h^degree only; the relative degree gain stays.
  have hc:(p A/h^A.card)*(h^A.card*(s+2*(Real.sqrt b/h))^A.card)=
      p A*(s+2*(Real.sqrt b/h))^A.card:=by
    field_simp [hp0];ring
  have hpow:(s+2*(Real.sqrt b/h))^A.card≤q^4:=
    (pow_le_pow_left₀ hr hRow _).trans (pow_le_pow_right_of_le_one₀ hq hq1 hDeg)
  -- The exact expression is independent of the now cancelled h.
  rw [hc]
  simpa [mul_comm] using mul_le_mul_of_nonneg_left hpow (hp A)

end
end Step17Source.Occupied.Marked
