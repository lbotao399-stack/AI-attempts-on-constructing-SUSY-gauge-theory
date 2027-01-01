import ActualOldLaterPhysicalRoleBank432
import ActualOldLaterNextBasisEnvelope432

/-! General actual later physical role version of the exact
per-output basis price. The numerical donor is unchanged:
same physical O/C labels, input h^n once, whole graph price.
No startup initial-owner certificate is required for a prior
later K coefficient. Actual true selected role support and
physical coefficient prices stay explicit. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
open XuGap.ActualExteriorCoefficientRead851 XuGap.ActualRecordPathAssignments851
open XuGap.ActualPathMatrixWickRead851 XuGap.ActualWickGeneratedBase851 XuGap.ActualWickPhysicalKey851
open scoped BigOperators
noncomputable section
variable {N M:ℕ+}{G E K Optional Mark Chart:Type}
  [Fintype G][DecidableEq G][Fintype E][DecidableEq E]
  [DecidableEq K][DecidableEq Optional][Fintype Mark][LinearOrder Mark]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable [LinearOrder (Slot N.val)][LinearOrder (SignedSlot (Slot N.val))]
variable [LinearOrder (SignedSlot (Slot M.val))]
local notation "Read" => OldPhysicalRead (N:=N)(M:=M)

variable (D SLog:PathMatrix G G)(mult:ActualStageExponentKey D SLog E→ℕ)
local notation "Role" => ActualOldComponentInheritedRole432 D SLog mult
local notation "Prior" => ActualOldChronologicalInheritedBank432
  (N:=N)(E:=E)(S:=Optional)(K:=K)(Mark:=Mark)(mult:=fun e=>mult (.inl e))
variable (roles:List Role)(T:Chart→Prior)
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

theorem actualOldLaterPhysicalRoleBasisEnvelope_bound432
    (odd:Mark→Bool)(I:Finset Mark)(h:ℝ)(hh:0<h)
    (choices:List (Finset Mark×Finset Mark))
    (u:Chart→ActualOldDuhamelReadWord432 (Slot N.val) Read)
    (divisor:Chart→ℂ)(V:Chart→OldInheritedExt432 M.val)
    (oldPrice compPrice divPrice:ℝ)(gPrice:Finset Out→ℝ)
    (hOld:∀z,‖actualOutputCoefficient A
      (actualOldLaterPhysicalRoleChoice432 D SLog mult (T z) roles odd I choices)‖≤oldPrice)
    (hComp:∀z,‖actualOutputCoefficient C ((u z).term.1 • actualComparisonCanonicalSymbol (u z).term.2)‖≤compPrice)
    (hDiv:∀z,‖divisor z‖≤divPrice)
    (hG:∀z B,‖actualOutputCoefficient B (V z)‖≤gPrice B)
    (wo:∀i:K0,∀j:Out,OP.Path i j→ℝ)(wp:∀i j:K0,CP.Path i j→ℝ)
    (hoo:∀z i j p,‖(actualOldResolvedOpen432 N M (W z)).bank.coef i j ((ho z).shape i j p)‖≤wo i j p)
    (hcp:∀z i j p,‖(actualOldResolvedPair432 N M (W z)).bank.coef i j ((hc z).shape i j p)‖≤wp i j p)
    (z:Chart)(d:ActualOldLaterInheritedWickAssignment432 W0 A C)(out:Finset Out):
    ‖actualOutputCoefficient out (actualOldLaterPhysicalRoleAssignedVector432 D SLog mult
      (W z) (T z) roles odd I h choices (u z) A C (divisor z) (V z)
      (actualPhysicalAssignmentTransport432 key (ho z) (hc z) d))‖≤
      actualOldLaterNextBasisEnvelope432 W0 A C h oldPrice compPrice divPrice gPrice wo wp d out:=by
  classical
  let scalar:=fun z:Chart=>(h:ℂ)^(A.card+C.card)*
    actualOutputCoefficient A
      (actualOldLaterPhysicalRoleChoice432 D SLog mult (T z) roles odd I choices)*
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
  unfold actualOldLaterPhysicalRoleAssignedVector432
  rw [hn,←actualOldPulledVector_eq_transported432 key (ho z) (hc z) d h]
  exact actualChartPostWickPerBasisEnvelope_bound432
    (fun z=>actualPhysicalOpenPullCoeff432 key (ho z))
    (fun z=>actualPhysicalPairPullCoeff432 key (hc z))
    (fun _ p=>p.1)
    (fun i p=>wo (key i) p.1 p.2) (fun i j p=>wp (key i) (key j) p) h
    scalar V _ gPrice (fun z i p=>hoo z (key i) p.1 p.2)
    (fun z i j p=>hcp z (key i) (key j) p) hscalar hG z d out

/- The actualOldLaterNextBasisEnvelope_mass432 theorem is already
independent of startup D/R/P and applies unchanged to this new
receiver. This file does not assume physical absolute radius≤1. -/

end
end Step17Source.Occupied.Marked
