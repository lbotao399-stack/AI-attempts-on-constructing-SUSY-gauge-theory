import ActualOldInheritedChosenBasisProvenance432
import Step05ActualEvenExternalBankProductComm432
import Step05ActualExternalBankProductAssociativity432
import Step05ActualEvenExternalBankOrderedPermutation432
import ActualExplicitProvenanceChainFiberJan02

/-! Exact native chosen monomial receiver for the original prior
provenance, keeping actual external mark sign and canonical basis.
The combined-even monomial swap is the literal original strict
donor, not a scalar parity guess. Full native import replay pending. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualExteriorCoefficientRead851
open OriginalActualThreeListArgumentMatrices948
variable {Mark O:Type}[LinearOrder Mark][Fintype Mark][LinearOrder O][Fintype O]
local notation "V"=>O→₀ℂ
local notation "Ext"=>ExteriorAlgebra ℂ V

/-- Actual original canonical basis product lies in the unique
union basis ray. This uses the literal actual canonical word,
not an inferred sign from numerical coefficient nonzero. -/
theorem actualExplicitCanonicalBasisUnionRayJan02(B C A:Finset O)
    (hA:B∪C=A):
    actualOutputBasis B*actualOutputBasis C=
      actualOutputCoefficient A (actualOutputBasis B*actualOutputBasis C) • actualOutputBasis A:=by
  classical
  have hB:actualOutputBasis B=openProduct (signedBasis O) (B.sort (·≤·)):=by
    simpa using actualSortedOpenBasis (B.sort (·≤·)) (Finset.sort_sorted_lt _)
  have hC:actualOutputBasis C=openProduct (signedBasis O) (C.sort (·≤·)):=by
    simpa using actualSortedOpenBasis (C.sort (·≤·)) (Finset.sort_sorted_lt _)
  rw [hB,hC]
  have happ:∀x y:List O,openProduct (signedBasis O) x*openProduct (signedBasis O) y=
      openProduct (signedBasis O) (x++y):=by
    intro x y
    induction x with
    | nil=>simp [openProduct]
    | cons a x ih=>simp [openProduct,ih,mul_assoc]
  rw [happ]
  let w:=B.sort (·≤·)++C.sort (·≤·)
  change openProduct (signedBasis O) w=
    actualOutputCoefficient A (openProduct (signedBasis O) w) • actualOutputBasis A
  rw [←actualCanonicalOpenExact (signedBasis O) w]
  cases he:actualCanonicalOpen w with
  | none=>simp [evalOpen]
  | some p=>
    rcases p with ⟨z,l⟩
    have hd:=actualCanonicalOpenData w z l he
    have hset:l.toFinset=A:=by
      rw [hd.2.1.toFinset_eq]
      simp [w,hA]
    rw [evalOpen,←actualSortedOpenBasis l hd.2.2,hset,map_smul]
    simp [actualOutputCoefficient]

/-- Selected one genuine prior role coefficient and its exact
first canonical basis, not a sum over alternative bases. -/
def actualExplicitPriorMonoJan02(B:Finset O)(c:ℂ):ActualExteriorWordTerm432 O:=
  (c,(B.sort (·≤·)).map (signedBasis O))

theorem actualExplicitPriorMonoValueJan02(B:Finset O)(c:ℂ):
    actualExteriorWordTermValue432 (actualExplicitPriorMonoJan02 B c)=c • actualOutputBasis B:=by
  rw [show actualOutputBasis B=openProduct (signedBasis O) (B.sort (·≤·)) from
      by simpa using actualSortedOpenBasis (B.sort (·≤·)) (Finset.sort_sorted_lt _),
    actualOpenProductList]
  simp [actualExteriorWordTermValue432,actualExplicitPriorMonoJan02,actualExteriorVectorWord432,List.map_map]

/-- Exact marked chosen prior adjacent swap: each actual source
monomial satisfies its combined-even parity, while the original
external mark split is retained. The coefficient may vanish;
the identity does not derive a sign from that zero. -/
theorem actualExplicitPriorChosenSwapJan02(odd:Mark→Bool)(I J:Finset Mark)
    (B C:Finset O)(b c:ℂ)(hd:Disjoint I J)
    (hb:B.card%2=actualExternalOddCount432 odd I%2)
    (hc:C.card%2=actualExternalOddCount432 odd J%2):
    actualExternalProductSign odd I J • ((b • actualOutputBasis B)*(c • actualOutputBasis C):Ext)=
    actualExternalProductSign odd J I • ((c • actualOutputBasis C)*(b • actualOutputBasis B):Ext):=by
  have hp:=actualParityTermSwap432 odd I J hd
    (actualExplicitPriorMonoJan02 B b) (actualExplicitPriorMonoJan02 C c)
    (by simpa [actualExplicitPriorMonoJan02] using hb)
    (by simpa [actualExplicitPriorMonoJan02] using hc)
  simpa only [actualExplicitPriorMonoValueJan02] using hp

/-- A selected fixed-mark, fixed-basis rank-one role is an even
external bank under the original physical parity theorem.
This allows the original bank assoc/comm to regroup the
actual chosen numbered roles by genuine components without
dropping any external mark signs. -/
def actualExplicitPriorChosenBankJan02(I:Finset Mark)(B:Finset O)(c:ℂ):Finset Mark→Ext:=
  fun J=>if J=I then c • actualOutputBasis B else 0

theorem actualExplicitPriorChosenBankEvenJan02(odd:Mark→Bool)(I:Finset Mark)(B:Finset O)(c:ℂ)
    (h:c≠0→B.card%2=actualExternalOddCount432 odd I%2):
    actualEvenExternalBank432 odd (actualExplicitPriorChosenBankJan02 I B c):=by
  classical
  intro J
  by_cases he:J=I
  · subst J
    by_cases hz:c=0
    · exact ⟨[],by simp [actualExplicitPriorChosenBankJan02,hz,actualExteriorWordTermSum432],by simp⟩
    · refine ⟨[actualExplicitPriorMonoJan02 B c],?_,?_⟩
      · simp [actualExplicitPriorChosenBankJan02,actualExteriorWordTermSum432,actualExplicitPriorMonoValueJan02]
      · intro v hv
        simp only [List.mem_singleton] at hv
        subst v
        simpa [actualExplicitPriorMonoJan02] using h hz
  · exact ⟨[],by simp [actualExplicitPriorChosenBankJan02,he,actualExteriorWordTermSum432],by simp⟩

/-- Actual original external product of two chosen monomial
banks has one exact disjoint mark split, not a separate
combinatorial multiplicity. This is the literal selected
term before any positive estimate. -/
theorem actualExplicitPriorChosenBankPairJan02(odd:Mark→Bool)(I J S:Finset Mark)
    (B C:Finset O)(b c:ℂ):
    actualEvaluatedExternalProduct odd
      (actualExplicitPriorChosenBankJan02 I B b)
      (actualExplicitPriorChosenBankJan02 J C c) S=
    if Disjoint I J∧I∪J=S then
      actualExternalProductSign odd I J • ((b • actualOutputBasis B)*(c • actualOutputBasis C):Ext)
    else 0:=by
  classical
  unfold actualEvaluatedExternalProduct
  rw [Finset.sum_eq_single I]
  · rw [Finset.sum_eq_single J]
    · simp [actualExplicitPriorChosenBankJan02]
    · intro J' _ hn
      simp [actualExplicitPriorChosenBankJan02,hn]
    · simp
  · intro I' _ hn
    simp [actualExplicitPriorChosenBankJan02,hn]
  · simp

/-- Exact two-role canonical ray reentry with original external
sign and the literal actual basis convolution coefficient. -/
theorem actualExplicitPriorChosenBankJoinJan02(odd:Mark→Bool)(I J:Finset Mark)
    (B C:Finset O)(b c:ℂ)(hd:Disjoint I J):
    actualEvaluatedExternalProduct odd
      (actualExplicitPriorChosenBankJan02 I B b)
      (actualExplicitPriorChosenBankJan02 J C c)=
      actualExplicitPriorChosenBankJan02 (I∪J) (B∪C)
        (actualExternalProductSign odd I J*b*c*
          actualOutputCoefficient (B∪C) (actualOutputBasis B*actualOutputBasis C)):=by
  classical
  funext S
  rw [actualExplicitPriorChosenBankPairJan02]
  by_cases hs:I∪J=S
  · rw [if_pos ⟨hd,hs⟩,actualExplicitPriorChosenBankJan02,if_pos hs.symm,
      smul_mul_smul_comm,actualExplicitCanonicalBasisUnionRayJan02 B C (B∪C) rfl]
    simp [smul_smul,mul_assoc]
  · rw [if_neg (fun h=>hs h.2),actualExplicitPriorChosenBankJan02,if_neg hs.symm]

/-- Actual selected numbered monomial role lists may be
regrouped by the genuine component fibers via the original
strict ordered even-bank permutation theorem. Each role has
its own combined-even physical parity receipt (zero allowed).
No independent local sum has been taken. -/
theorem actualExplicitChosenBankRegroupJan02(odd:Mark→Bool)
    (l r:List (Finset Mark→Ext))(hp:l.Perm r)
    (h:∀F∈l,actualEvenExternalBank432 odd F):
    actualFullBankOrderedProd odd l=actualFullBankOrderedProd odd r:=
  actualFullBankOrderedProdPerm432 odd l r hp h

section ActualOldPrior
open XuGap.ActualFiniteSU2OverlapU01
variable {N:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local notation "SlotB"=>SignedSlot (Slot N.val)
local notation "Bs"=>Finset SlotB
local notation "ExtB"=>OldInheritedExt432 N.val
variable [LinearOrder SlotB][Fintype SlotB]

/-- Exactly the genuine selected original prior basis choice
at each role, storing a rank-one external bank supported at
its first mark set. All original numbered empty roles remain. -/
def actualExplicitPriorChosenMonoListJan02:
    List (Finset Mark→ExtB)→List(Finset Mark×Finset Mark)→
      List(Bs×Bs)→List (Finset Mark→ExtB)
  | F::w,(I,J)::cs,(B,C)::bs=>
    actualExplicitPriorChosenBankJan02 I B (actualOutputCoefficient B (F I))::
      actualExplicitPriorChosenMonoListJan02 w cs bs
  | _,_,_=>[]

/-- Exact original chosen scalar is the canonical union-basis
coefficient of this rank-one product; all original external
split signs and basis signs occur once in the selected recursion. -/
theorem actualExplicitPriorChosenMonoProductJan02(odd:Mark→Bool)
    (w:List (Finset Mark→ExtB))(S:Finset Mark)(cs:List(Finset Mark×Finset Mark))
    (A:Bs)(bs:List(Bs×Bs))
    (hcs:ActualExplicitProvenanceChainFiberJan02.valid S cs)
    (hbs:actualOldValidBasisProvenance432 A bs)
    (hc:cs.length=w.length)(hb:bs.length=w.length):
    actualFullBankOrderedProd odd (actualExplicitPriorChosenMonoListJan02 w cs bs)=
    actualExplicitPriorChosenBankJan02 S A
      (actualOldInheritedChosenProvenance432 odd w S cs A bs):=by
  classical
  induction w generalizing S cs A bs with
  | nil=>
    cases cs with
    | cons q qs=>simp at hc
    | nil=>
      cases bs with
      | cons q qs=>simp at hb
      | nil=>
        have hS:S=∅:=hcs
        have hA:A=∅:=hbs
        subst S;subst A
        have hunit:actualOutputBasis (O:=SlotB) ∅=(1:ExtB):=by
          simpa [openProduct] using actualSortedOpenBasis (O:=SlotB) [] (by simp)
        funext J
        simp [actualExplicitPriorChosenMonoListJan02,actualFullBankOrderedProd,actualFullBankUnit,
          actualOldInheritedChosenProvenance432,actualExplicitPriorChosenBankJan02,hunit]
  | cons F w ih=>
    cases cs with
    | nil=>simp at hc
    | cons ij cs=>
      cases bs with
      | nil=>simp at hb
      | cons bc bs=>
        rcases ij with ⟨I,J⟩
        rcases bc with ⟨B,C⟩
        rcases hcs with ⟨hd,hu,hTail⟩
        rcases hbs with ⟨hbd,hbu,hbt⟩
        simp only [actualExplicitPriorChosenMonoListJan02,actualFullBankOrderedProd]
        rw [ih J cs C bs hTail hbt (by simpa using hc) (by simpa using hb),
          actualExplicitPriorChosenBankJoinJan02 odd I J B C _ _ hd,
          hu,hbu]
        simp [actualOldInheritedChosenProvenance432,hd,hu]

end ActualOldPrior
end Step17Source.Occupied.Marked
