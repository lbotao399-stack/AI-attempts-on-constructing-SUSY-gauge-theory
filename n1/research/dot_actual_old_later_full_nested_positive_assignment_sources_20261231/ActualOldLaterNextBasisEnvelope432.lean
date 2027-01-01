import ActualOldLaterChartUniformCompleteChoices432
import ActualChartPostWickPerBasisEnvelope432

/-! Construct the NEXT prior coefficient common output-basis
envelope from one actual later selected old/comp branch.
Unlike a total chart-wise L1 bound, each output basis has
its own common physical majorant, including the actual
postgraph exterior multiplication kernel. -/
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
variable (A C:Basis)
local notation "key" => actualOldLaterInheritedThreeListKey432 A C
local instance (i:Fin _):Fintype (OpenOccurrence key OP i):=by
  letI:∀out:Out,Fintype (OP.Path (key i) out):=fun out=>OP.finite (key i) out
  infer_instance

/-- Literal fixed assigned branch common per-output-basis
price, with physical input h^n and separately supplied true
common prior/whole word basis and selected divisor. -/
def actualOldLaterNextBasisEnvelope432
    (h:ℝ)(oldPrice compPrice divPrice:ℝ)(gPrice:Finset Out→ℝ)
    (wo:∀i:K0,∀j:Out,OP.Path i j→ℝ)(wp:∀i j:K0,CP.Path i j→ℝ)
    (d:ActualOldLaterInheritedWickAssignment432 W0 A C)(out:Finset Out):ℝ:=
  actualChartPostWickPerBasisEnvelope432 (fun i (p:OpenOccurrence key OP i)=>p.1)
    (fun i p=>wo (key i) p.1 p.2) (fun i j p=>wp (key i) (key j) p) h
    (h^(A.card+C.card)*oldPrice*compPrice*divPrice) gPrice d out

theorem actualOldLaterNextBasisEnvelope_bound432
    (odd:Mark→Bool)(I:Finset Mark)(h:ℝ)(hh:0<h)
    (choices:List (Finset Mark×Finset Mark))
    (u:Chart→ActualOldDuhamelReadWord432 (Slot N.val) Read)
    (divisor:Chart→ℂ)(G:Chart→OldInheritedExt432 M.val)
    (oldPrice compPrice divPrice:ℝ)(gPrice:Finset Out→ℝ)
    (hOld:∀z,‖actualOutputCoefficient A
      (actualOldChronologicalInheritedChoice432 odd (O.keys.map ((T z).entry D R P)) I choices)‖≤oldPrice)
    (hComp:∀z,‖actualOutputCoefficient C ((u z).term.1 • actualComparisonCanonicalSymbol (u z).term.2)‖≤compPrice)
    (hDiv:∀z,‖divisor z‖≤divPrice)
    (hG:∀z B,‖actualOutputCoefficient B (G z)‖≤gPrice B)
    (wo:∀i:K0,∀j:Out,OP.Path i j→ℝ)(wp:∀i j:K0,CP.Path i j→ℝ)
    (hoo:∀z i j p,‖(actualOldResolvedOpen432 N M (W z)).bank.coef i j ((ho z).shape i j p)‖≤wo i j p)
    (hcp:∀z i j p,‖(actualOldResolvedPair432 N M (W z)).bank.coef i j ((hc z).shape i j p)‖≤wp i j p)
    (z:Chart)(d:ActualOldLaterInheritedWickAssignment432 W0 A C)(out:Finset Out):
    ‖actualOutputCoefficient out (actualOldLaterInheritedMarkAssignedVector432 D R P O
      (T z) (W z) odd I h choices (u z) A C (divisor z) (G z)
      (actualPhysicalAssignmentTransport432 key (ho z) (hc z) d))‖≤
      actualOldLaterNextBasisEnvelope432 W0 A C h oldPrice compPrice divPrice gPrice wo wp d out:=by
  classical
  let scalar:=fun z:Chart=>(h:ℂ)^(A.card+C.card)*
    actualOutputCoefficient A (actualOldChronologicalInheritedChoice432 odd
      (O.keys.map ((T z).entry D R P)) I choices)*
    actualOutputCoefficient C ((u z).term.1 • actualComparisonCanonicalSymbol (u z).term.2)*
    divisor z
  have hn:(actualOldThreeListWord ([]:List (OldRawIndex N.val))
      (A.sort (·≤·)) (C.sort (·≤·))).length=A.card+C.card:=by simp [actualOldThreeListWord]
  have hscalar:∀z,‖scalar z‖≤h^(A.card+C.card)*oldPrice*compPrice*divPrice:=by
    intro z
    have h0:0≤oldPrice:=(norm_nonneg _).trans (hOld z)
    have h1:0≤compPrice:=(norm_nonneg _).trans (hComp z)
    have h2:0≤divPrice:=(norm_nonneg _).trans (hDiv z)
    simp only [scalar,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hh]
    gcongr <;> first | apply hOld | apply hComp | apply hDiv
  unfold actualOldLaterInheritedMarkAssignedVector432
  rw [hn,←actualOldPulledVector_eq_transported432 key (ho z) (hc z) d h]
  exact actualChartPostWickPerBasisEnvelope_bound432
    (fun z=>actualPhysicalOpenPullCoeff432 key (ho z))
    (fun z=>actualPhysicalPairPullCoeff432 key (hc z))
    (fun _ p=>p.1)
    (fun i p=>wo (key i) p.1 p.2) (fun i j p=>wp (key i) (key j) p) h
    scalar G _ gPrice (fun z i p=>hoo z (key i) p.1 p.2)
    (fun z i j p=>hcp z (key i) (key j) p) hscalar hG z d out

theorem actualOldLaterNextBasisEnvelope_mass432
    (h s b:ℝ)(hh:0<h)(hb:0<b)
    (oldPrice compPrice divPrice:ℝ)(hOld:0≤oldPrice)(hComp:0≤compPrice)(hDiv:0≤divPrice)
    (gPrice:Finset Out→ℝ)(hG:∀B,0≤gPrice B)
    (wo:∀i:K0,∀j:Out,OP.Path i j→ℝ)(wp:∀i j:K0,CP.Path i j→ℝ)
    (hwo:∀i j p,0≤wo i j p)(hwp:∀i j p,0≤wp i j p)
    (hopen:∀i,∑j:Out,∑p,wo i j p≤s)(hpair:∀i,∑j:K0,∑p,wp i j p≤b):
    (∑d:ActualOldLaterInheritedWickAssignment432 W0 A C,∑out:Finset Out,
      actualOldLaterNextBasisEnvelope432 W0 A C h oldPrice compPrice divPrice gPrice wo wp d out)≤
      oldPrice*compPrice*divPrice*(∑B:Finset Out,gPrice B)*(h*s+2*Real.sqrt b)^(A.card+C.card):=by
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
    ho0 hc0 (h^(A.card+C.card)*oldPrice*compPrice*divPrice) gPrice (by positivity) hG
  refine hm.trans_eq ?_
  have hn:(actualOldThreeListWord ([]:List (OldRawIndex N.val))
      (A.sort (·≤·)) (C.sort (·≤·))).length=A.card+C.card:=by simp [actualOldThreeListWord]
  have hv:h*(s+2*(Real.sqrt b/h))=h*s+2*Real.sqrt b:=by field_simp [ne_of_gt hh] <;> ring
  rw [hn,←hv,mul_pow]
  ring

end
end Step17Source.Occupied.Marked
