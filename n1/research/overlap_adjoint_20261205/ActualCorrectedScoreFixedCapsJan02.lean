import ActualExplicitSelectedScoreFactorsJan02
import ActualOldSelectedGraphScalarBasisPrice432

/-! Exact static cap list on the original chosen-prior, post-role and
Wick factors. Current full chart cap uses genuine uniform numbered
leaf prices; previous grouped emission receipt remains actual input.
Source-only pending native closure. -/
namespace Step17Source.Occupied.Marked
noncomputable section
variable {Z:Type}

def actualCorrectedFixedScoreBoundJan02(live:Z→Prop)
    (F:List (Z→ℝ))(C:List ℝ):Prop:=
  List.Forall₂ (fun f c=>0≤c∧∀z,live z→0≤f z∧f z≤c) F C

theorem actualCorrectedFixedScoreBoundMapJan02 {K:Type}
    (live:Z→Prop)(ks:List K)(F:K→Z→ℝ)(C:K→ℝ)
    (h:∀k,0≤C k∧∀z,live z→0≤F k z∧F k z≤C k):
    actualCorrectedFixedScoreBoundJan02 live (ks.map F) (ks.map C):=by
  induction ks with
  | nil=>exact .nil
  | cons k ks ih=>exact .cons (h k) ih

theorem actualCorrectedFixedScoreBoundAppendJan02(live:Z→Prop)
    (F F':List (Z→ℝ))(C C':List ℝ)
    (h:actualCorrectedFixedScoreBoundJan02 live F C)
    (h':actualCorrectedFixedScoreBoundJan02 live F' C'):
    actualCorrectedFixedScoreBoundJan02 live (F++F') (C++C'):=by
  induction h with
  | nil=>exact h'
  | cons h0 h1 ih=>exact .cons h0 ih

theorem actualCorrectedFixedScoreCapsJan02(live:Z→Prop)(R:Z→ℝ)
    (F:List (Z→ℝ))(C:List ℝ)(h:actualCorrectedFixedScoreBoundJan02 live F C):
    actualExplicitScoreFactorPricesJan02 live R F (C.map (fun c=>(c,0))):=by
  unfold actualExplicitScoreFactorPricesJan02
  induction h with
  | nil=>exact .nil
  | cons h0 h1 ih=>
    apply List.Forall₂.cons _ ih
    refine ⟨h0.1,?_⟩
    intro z hz
    simpa using h0.2 z hz

open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open OriginalActualThreeListArgumentMatrices948 XuGap.ActualExteriorCoefficientRead851
variable {N:ℕ+}{Mark:Type}[Fintype Mark][LinearOrder Mark]
local instance : NeZero N.val:=⟨N.ne_zero⟩
variable [LinearOrder (SignedSlot (Slot N.val))]
local notation "Basis"=>Finset (SignedSlot (Slot N.val))

def actualCorrectedChosenPriorStaticCapsJan02
    (C:List (Finset Mark→Basis→ℝ))(I:Finset Mark)
    (cs:List (Finset Mark×Finset Mark))(A:Basis)(bs:List (Basis×Basis)):List ℝ:=
  ((actualExplicitChosenPriorFactorsJan02 (Z:=Unit)
    (C.map (fun c _=>c)) I cs A bs).map (fun f=>f ()))

/-- The exact actual prior recursion has at most two factors
per actual chosen role and one terminal invalid zero. -/
theorem actualCorrectedChosenPriorStaticCapsLengthJan02
    (C:List (Finset Mark→Basis→ℝ))(I:Finset Mark)
    (cs:List (Finset Mark×Finset Mark))(A:Basis)(bs:List (Basis×Basis)):
    (actualCorrectedChosenPriorStaticCapsJan02 C I cs A bs).length≤2*C.length+1:=by
  classical
  unfold actualCorrectedChosenPriorStaticCapsJan02
  simp only [List.length_map]
  induction C generalizing I cs A bs with
  | nil=>
    cases cs <;> cases bs <;>
      simp only [List.map_nil,actualExplicitChosenPriorFactorsJan02,List.length_nil]
    all_goals try split <;> simp
  | cons f fs ih=>
    cases cs <;> cases bs <;>
      simp only [List.map_cons,actualExplicitChosenPriorFactorsJan02,List.length_cons,List.length_nil]
    all_goals try omega
    rename_i ij cs bc bs
    split
    · have h:=ih ij.2 cs bc.2 bs
      simp only [List.length_cons]
      omega
    · simp

/-- Same exact chosen chain and collision factors; no independently
chosen outside completion or extra factorial. -/
theorem actualCorrectedChosenPriorStaticCapsBoundJan02
    (live:Z→Prop)(F:List (Z→Finset Mark→Basis→ℝ))
    (C:List (Finset Mark→Basis→ℝ))
    (h:List.Forall₂ (fun f c=>∀I B,0≤c I B∧∀z,live z→0≤f z I B∧f z I B≤c I B) F C)
    (I:Finset Mark)(cs:List (Finset Mark×Finset Mark))(A:Basis)(bs:List (Basis×Basis)):
    actualCorrectedFixedScoreBoundJan02 live
      (actualExplicitChosenPriorFactorsJan02 F I cs A bs)
      (actualCorrectedChosenPriorStaticCapsJan02 C I cs A bs):=by
  classical
  unfold actualCorrectedChosenPriorStaticCapsJan02
  induction h generalizing I cs A bs with
  | nil=>
    cases cs <;> cases bs <;> simp only [List.map_nil,actualExplicitChosenPriorFactorsJan02]
    · split
      · exact .nil
      · exact .cons ⟨by norm_num,fun _ _=>by norm_num⟩ .nil
    all_goals exact .cons ⟨by norm_num,fun _ _=>by norm_num⟩ .nil
  | cons h0 htail ih=>
    cases cs <;> cases bs <;> simp only [List.map_cons,actualExplicitChosenPriorFactorsJan02]
    all_goals try exact .cons ⟨by norm_num,fun _ _=>by norm_num⟩ .nil
    rename_i ij cs bc bs
    split
    · exact .cons (h0 ij.1 bc.1)
        (.cons ⟨norm_nonneg _,fun _ _=>⟨norm_nonneg _,le_rfl⟩⟩ (ih ij.2 cs bc.2 bs))
    · exact .cons ⟨by norm_num,fun _ _=>by norm_num⟩ .nil

end
end Step17Source.Occupied.Marked

namespace XuGap.ActualWickGeneratedBase851
open ActualWickOrderedRecords851 ActualRecordPathAssignments851 ActualGeneratedPathRow851
  XuGap.MagneticGrid
open Step17Source.Occupied.Marked
noncomputable section
variable {n:ℕ}{Z:Type}
variable {O:Fin n→Type}[∀i,Fintype (O i)]
variable {P:(i:Fin n)→Fin n→Type}[∀i j,Fintype (P i j)]

def actualCorrectedSelectedWickStaticCapsJan02
    (wo:∀i,O i→ℝ)(wp:∀i j,P i j→ℝ)(d:∀i,SlotChoice (O:=O)(P:=P) i):List ℝ:=
  ((actualExplicitSelectedWickFactorsJan02 (Z:=Unit) (fun _=>wo) (fun _=>wp) d).map
    (fun f=>f ()))

/-- Exactly one actual factor per numbered slot, or one
invalid matching zero. No countable path multiplicity appears
in this finite selected score length. -/
theorem actualCorrectedSelectedWickStaticCapsLengthJan02
    (wo:∀i,O i→ℝ)(wp:∀i j,P i j→ℝ)(d:∀i,SlotChoice (O:=O)(P:=P) i):
    (actualCorrectedSelectedWickStaticCapsJan02 wo wp d).length≤n+1:=by
  classical
  unfold actualCorrectedSelectedWickStaticCapsJan02 actualExplicitSelectedWickFactorsJan02
  simp only [List.length_map]
  split <;> simp

/-- Selected open/pair/accept on the original matching: h=1 exactly
as in the current unweighted coefficient score. Balance auxiliaries
for rooted sums are a separate original exact reweight. -/
theorem actualCorrectedSelectedWickStaticCapsBoundJan02
    (live:Z→Prop)(wo:Z→∀i,O i→ℝ)(wp:Z→∀i j,P i j→ℝ)
    (cO:∀i,O i→ℝ)(cP:∀i j,P i j→ℝ)(d:∀i,SlotChoice (O:=O)(P:=P) i)
    (hO:∀i q,0≤cO i q∧∀z,live z→0≤wo z i q∧wo z i q≤cO i q)
    (hP:∀i j q,0≤cP i j q∧∀z,live z→0≤wp z i j q∧wp z i j q≤cP i j q):
    actualCorrectedFixedScoreBoundJan02 live (actualExplicitSelectedWickFactorsJan02 wo wp d)
      (actualCorrectedSelectedWickStaticCapsJan02 cO cP d):=by
  classical
  unfold actualCorrectedSelectedWickStaticCapsJan02 actualExplicitSelectedWickFactorsJan02
  split
  · simp only [List.ofFn_eq_map,List.map_map,Function.comp_def]
    apply actualCorrectedFixedScoreBoundMapJan02
    intro i
    rcases d i with q|⟨q|q⟩
    · exact hO i q
    · simpa [actualPathChoiceWeight] using hP i q.1 q.2
    · norm_num [actualPathChoiceWeight]
  · exact .cons ⟨by norm_num,fun _ _=>by norm_num⟩ .nil

end
end XuGap.ActualWickGeneratedBase851
