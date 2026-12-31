import ActualOldLaterInheritedCompleteChoicePreSum432
import ActualOldPhysicalAssignmentPullTransportVector432

/-! Actual later no-new-birth marked path assignments:
choose a different permitted held chart AFTER each original
assignment label. All shape maps are the actual physical
O/C read source equivalences, not numerical coefficient
equalities. Common positive per-path caps and per-selected
old/word basis prices are explicit, so no sup/signed-sum
interchange. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
open XuGap.ActualExteriorCoefficientRead851 XuGap.ActualRecordPathAssignments851
open XuGap.ActualPathMatrixWickRead851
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
variable (A C:Finset (SignedSlot (Slot N.val)))
local notation "key" => actualOldLaterInheritedThreeListKey432 A C
local notation "OP" => (actualOldResolvedOpen432 N M W0).bank
local notation "CP" => (actualOldResolvedPair432 N M W0).bank

local instance (i:Fin _):Fintype (OpenOccurrence key OP i):=by
  letI:∀out:SignedSlot (Slot M.val),Fintype (OP.Path (key i) out):=fun out=>OP.finite (key i) out
  infer_instance
local instance (i:Fin _)(j:ActualSlots (Slot N.val)):Fintype (CP.Path (key i) j):=CP.finite (key i) j

/-- Same actual chosen external split record and one literal
Duhamel whole word at each actual permitted chart; the chosen
word's structural record/physical read receipt is external to
the numerical price. A separate chart is allowed for every
complete current assignment d. -/
theorem actualOldLaterChartUniformAssignment_bound432
    (odd:Mark→Bool)(I:Finset Mark)(h s b:ℝ)(hh:0<h)(hb:0<b)
    (choices:List (Finset Mark×Finset Mark))
    (u:Chart→ActualOldDuhamelReadWord432 (Slot N.val) Read)
    (divisor:Chart→ℂ)(G:Chart→OldInheritedExt432 M.val)
    (oldPrice compPrice divPrice graphPrice:ℝ)
    (hOld:∀z,‖actualOutputCoefficient A
      (actualOldChronologicalInheritedChoice432 odd (O.keys.map ((T z).entry D R P)) I choices)‖≤oldPrice)
    (hComp:∀z,‖actualOutputCoefficient C ((u z).term.1 • actualComparisonCanonicalSymbol (u z).term.2)‖≤compPrice)
    (hDiv:∀z,‖divisor z‖≤divPrice)(hG:∀z,actualExteriorL1 (G z)≤graphPrice)
    (wo:∀i:Fin _,OpenOccurrence key OP i→ℝ)
    (wp:∀i j:Fin _,CP.Path (key i) (key j)→ℝ)
    (hoo:∀z i p,‖actualPhysicalOpenPullCoeff432 key (ho z) i p‖≤wo i p)
    (hcp:∀z i j p,‖actualPhysicalPairPullCoeff432 key (hc z) i j p‖≤wp i j p)
    (hopen:∀i,∑p,wo i p≤s)(hpair:∀i,∑j,∑p,wp i j p≤b)
    (chooseChart:ActualPhysicalAssignment key OP CP→Chart)(z0:Chart):
    (∑d:ActualPhysicalAssignment key OP CP,
      actualExteriorL1 (actualOldLaterInheritedMarkAssignedVector432 D R P O
        (T (chooseChart d)) (W (chooseChart d)) odd I h choices (u (chooseChart d))
        A C (divisor (chooseChart d)) (G (chooseChart d))
        (actualPhysicalAssignmentTransport432 key (ho (chooseChart d)) (hc (chooseChart d)) d)))≤
      oldPrice*compPrice*divPrice*graphPrice*(h*s+2*Real.sqrt b)^(A.card+C.card):=by
  classical
  let n:ℕ:=(actualOldThreeListWord ([]:List (OldRawIndex N.val))
    (A.sort (·≤·)) (C.sort (·≤·))).length
  let scalar:=fun z:Chart=>(h:ℂ)^n *
    actualOutputCoefficient A (actualOldChronologicalInheritedChoice432 odd
      (O.keys.map ((T z).entry D R P)) I choices)*
    actualOutputCoefficient C ((u z).term.1 • actualComparisonCanonicalSymbol (u z).term.2)*
    divisor z
  have hn:n=A.card+C.card:=by simp [n,actualOldThreeListWord]
  have h0:0≤oldPrice:=(norm_nonneg _).trans (hOld z0)
  have h1:0≤compPrice:=(norm_nonneg _).trans (hComp z0)
  have h2:0≤divPrice:=(norm_nonneg _).trans (hDiv z0)
  have h3:0≤graphPrice:=(actualExteriorL1_nonneg _).trans (hG z0)
  have hscalar:∀z,‖scalar z‖≤h^n*oldPrice*compPrice*divPrice:=by
    intro z
    simp only [scalar,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hh]
    gcongr <;> first | apply hOld | apply hComp | apply hDiv
  have hsum:=actualChartUniformGeneratedPostWick432
    (fun z=>actualPhysicalOpenPullCoeff432 key (ho z))
    (fun z=>actualPhysicalPairPullCoeff432 key (hc z))
    (fun _ p=>p.1) wo wp h b s hh hb hoo hcp hopen hpair chooseChart z0
    scalar G (h^n*oldPrice*compPrice*divPrice) graphPrice
    (by positivity) h3 hscalar hG
  calc
    _=∑d:ActualPhysicalAssignment key OP CP,
      actualExteriorL1 (scalar (chooseChart d) •
        (G (chooseChart d)*actualChartGeneratedVector432
          (fun z=>actualPhysicalOpenPullCoeff432 key (ho z))
          (fun z=>actualPhysicalPairPullCoeff432 key (hc z))
          (fun _ p=>p.1) h (chooseChart d) d)):=by
      apply Finset.sum_congr rfl
      intro d _
      unfold actualOldLaterInheritedMarkAssignedVector432
      rw [←actualOldPulledVector_eq_transported432 key (ho (chooseChart d)) (hc (chooseChart d)) d h]
      rfl
    _≤_:=hsum.trans_eq (by
      have hv:h*(s+2*(Real.sqrt b/h))=h*s+2*Real.sqrt b:=by field_simp [ne_of_gt hh] <;> ring
      rw [←hv,mul_pow,←hn]
      ring)

end
end Step17Source.Occupied.Marked
