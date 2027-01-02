import ActualOldInheritedChosenBasisProvenance432
import ActualExplicitSelectedWickScoreMassJan02

/-! Exact ordered factors of the selected original positive score,
not a sum over unrelated outside completions. Native actual import
closure pending. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open OriginalActualThreeListArgumentMatrices948 XuGap.ActualExteriorCoefficientRead851
open scoped BigOperators
noncomputable section
variable {N:ℕ+}{Mark Z:Type}[Fintype Mark][LinearOrder Mark]
local instance : NeZero N.val:=⟨N.ne_zero⟩
variable [LinearOrder (SignedSlot (Slot N.val))]
local notation "Basis"=>Finset (SignedSlot (Slot N.val))

/-- The actual original chosen provenance recursion, split into
its individual positive factors. The original canonical
collision coefficient and invalid chain zero are retained. -/
def actualExplicitChosenPriorFactorsJan02:
    List (Z→Finset Mark→Basis→ℝ)→Finset Mark→List (Finset Mark×Finset Mark)→
      Basis→List (Basis×Basis)→List (Z→ℝ)
  | [],S,[],A,[]=>if S=∅∧A=∅ then [] else [fun _=>0]
  | F::rest,S,(I,J)::cs,A,(B,C)::bs=>
    if Disjoint I J∧I∪J=S then
      (fun z=>F z I B)::(fun _=>‖actualOutputCoefficient A
        (actualOutputBasis B*actualOutputBasis C)‖)::
      actualExplicitChosenPriorFactorsJan02 rest J cs C bs
    else [fun _=>0]
  | _,_,_,_,_=>[fun _=>0]

theorem actualExplicitChosenPriorFactors_prodJan02
    (F:List (Z→Finset Mark→Basis→ℝ))(S:Finset Mark)
    (cs:List (Finset Mark×Finset Mark))(A:Basis)(bs:List (Basis×Basis))(z:Z):
    ((actualExplicitChosenPriorFactorsJan02 F S cs A bs).map (fun f=>f z)).prod=
      actualOldInheritedChosenProvenancePrice432 (F.map (fun f=>f z)) S cs A bs:=by
  induction F generalizing S cs A bs with
  | nil=>cases cs <;> cases bs <;> simp [actualExplicitChosenPriorFactorsJan02,
      actualOldInheritedChosenProvenancePrice432] <;> split <;> simp
  | cons f fs ih=>
    cases cs <;> cases bs <;> simp only [actualExplicitChosenPriorFactorsJan02,
      List.map_cons,List.prod_cons,actualOldInheritedChosenProvenancePrice432,mul_one]
    rename_i ij cs bc bs
    split
    · rw [ih]
      ring
    · simp

/-- Exact product of the fixed genuine factor list. The degree
and constants are supplied individually by the actual primitive
hit bounds (not selected from the final signed coefficient).
The live predicate is the original full local scalar factor;
no extension of a small protected estimate to rough points. -/
def actualExplicitScoreFactorPricesJan02 (live:Z→Prop)(R:Z→ℝ)
    (F:List (Z→ℝ))(C:List (ℝ×ℕ)):Prop:=
  List.Forall₂ (fun f c=>0≤c.1∧∀z,live z→0≤f z∧f z≤c.1*(R z)^c.2) F C

/-- The fixed labelled price product is nonnegative without
requiring any live point: this follows from each actual chosen
leaf's nonnegative coefficient, not a new score premise. -/
theorem actualExplicitScoreCaps_nonnegJan02(live:Z→Prop)(R:Z→ℝ)
    (F:List (Z→ℝ))(C:List (ℝ×ℕ))
    (h:actualExplicitScoreFactorPricesJan02 live R F C):
    0≤(C.map Prod.fst).prod:=by
  unfold actualExplicitScoreFactorPricesJan02 at h
  induction h with
  | nil=>simp
  | cons h0 hrest ih=>
    simp only [List.map_cons,List.prod_cons]
    exact mul_nonneg h0.1 ih

theorem actualExplicitScoreFactors_polyJan02(live:Z→Prop)(R:Z→ℝ)
    (F:List (Z→ℝ))(C:List (ℝ×ℕ))
    (h:actualExplicitScoreFactorPricesJan02 live R F C)
    (z:Z)(hz:live z)(hr:0≤R z):
    0≤(F.map (fun f=>f z)).prod ∧
      (F.map (fun f=>f z)).prod≤(C.map Prod.fst).prod*(R z)^(C.map Prod.snd).sum:=by
  unfold actualExplicitScoreFactorPricesJan02 at h
  induction h with
  | nil=>simp
  | cons h0 hrest ih=>
    simp only [List.map_cons,List.prod_cons,List.sum_cons,pow_add]
    refine ⟨mul_nonneg (h0.2 z hz).1 ih.1,?_⟩
    calc
      _≤_ := mul_le_mul (h0.2 z hz).2 ih.2 ih.1 (mul_nonneg h0.1 (pow_nonneg hr _))
      _=_ := by ring

end
end Step17Source.Occupied.Marked

namespace XuGap.ActualWickGeneratedBase851
open ActualWickOrderedRecords851 ActualRecordPathAssignments851 ActualGeneratedPathRow851
  XuGap.MagneticGrid
open scoped BigOperators
noncomputable section
variable {n:ℕ}{Z:Type}
variable {O:Fin n→Type}[∀i,Fintype (O i)]
variable {P:(i:Fin n)→Fin n→Type}[∀i j,Fintype (P i j)]

/-- EXACT selected valid bare Wick price exposed one numbered
slot at a time; accept is 1 and invalid matching is zero.
No product with all possible paths independently selected. -/
def actualExplicitSelectedWickFactorsJan02
    (wo:Z→∀i,O i→ℝ)(wp:Z→∀i j,P i j→ℝ)
    (d:∀i,SlotChoice (O:=O)(P:=P) i):List (Z→ℝ):=by
  classical
  exact if actualJoinedDecorationValid432 (Function.Embedding.refl (Fin n))
      (fun i=>actualChoiceDecoration851 (actualPathChoiceKey (d i))) then
    List.ofFn (fun i z=>actualPathChoiceWeight (wo z i) (wp z i) 1 (d i))
  else [fun _=>0]

theorem actualExplicitSelectedWickFactors_prodJan02
    (wo:Z→∀i,O i→ℝ)(wp:Z→∀i j,P i j→ℝ)
    (d:∀i,SlotChoice (O:=O)(P:=P) i)(z:Z):
    ((actualExplicitSelectedWickFactorsJan02 wo wp d).map (fun f=>f z)).prod=
      actualExplicitSelectedBarePriceJan02 (wo z) (wp z) 1 d:=by
  classical
  unfold actualExplicitSelectedWickFactorsJan02 actualExplicitSelectedBarePriceJan02
    actualValidPathBareWeight851
  split <;> simp [List.map_ofFn,List.prod_ofFn]

end
end XuGap.ActualWickGeneratedBase851
