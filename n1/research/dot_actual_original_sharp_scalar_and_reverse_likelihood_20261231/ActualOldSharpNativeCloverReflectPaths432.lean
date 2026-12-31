import ActualOldSharpNativeCloverTranslateRename432

/-! Literal fundamental old microscopic signed path reflection
using actual SeaTranslations reflection at reverseSite (μ
coordinate −x−1), not a changed AP spin convention. Positive
and negative stored predecessor reads exact. Source-only. -/
namespace XuGap
noncomputable section
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 SeaTranslations
open scoped Matrix BigOperators
variable {n:ℕ}[NeZero n]

def actualOldCloverMirrorLetter432(μ:Fin 4)(s:ActualMicroscopicRowsU01.Step):
    ActualMicroscopicRowsU01.Step:=(s.1,if s.1=μ then !s.2 else s.2)

theorem actualOldReverseRetreatAlong432(μ:Fin 4)(x:Site n):
    reverseSite μ (retreat x μ)=advance (reverseSite μ x) μ:=by
  have h:=reverse_along μ (retreat x μ)
  rw [actualOldAdvanceRetreat432] at h
  have hh:=congrArg (fun y=>advance y μ) h
  rw [actualOldAdvanceRetreat432] at hh
  exact hh.symm

theorem actualOldReverseRetreatCross432{μ i:Fin 4}(h:i≠μ)(x:Site n):
    reverseSite μ (retreat x i)=retreat (reverseSite μ x) i:=by
  rw [←retreat_advance (reverseSite μ (retreat x i)) i,←reverse_cross h,actualOldAdvanceRetreat432]

theorem actualOldHolonomyMirrorMove432(μ:Fin 4)(x:Site n)(s:ActualMicroscopicRowsU01.Step):
    reverseSite μ (move x s)=move (reverseSite μ x) (actualOldCloverMirrorLetter432 μ s):=by
  rcases s with ⟨i,b⟩
  by_cases h:i=μ
  · subst i
    cases b <;> simp [move,actualOldCloverMirrorLetter432,reverse_along,actualOldReverseRetreatAlong432]
  · cases b <;> simp [move,actualOldCloverMirrorLetter432,h,reverse_cross h,actualOldReverseRetreatCross432 h]

theorem actualOldHolonomyMirrorRead432(μ:Fin 4)(U:Config n)(x:Site n)
    (s:ActualMicroscopicRowsU01.Step):
    edge (mirrored μ U) x s=edge U (reverseSite μ x) (actualOldCloverMirrorLetter432 μ s):=by
  rcases s with ⟨i,b⟩
  by_cases h:i=μ
  · subst i
    cases b
    · simp [edge,actualOldCloverMirrorLetter432,along_link,flipEnd,actualOldAdvanceRetreat432,
        fund_inv,star_star]
    · simp [edge,actualOldCloverMirrorLetter432,along_link,flipEnd,reverse_along,fund_inv]
  · cases b <;> simp [edge,actualOldCloverMirrorLetter432,h,cross_link h,
      actualOldReverseRetreatCross432 h]

theorem actualOldHolonomyMirror432(μ:Fin 4)(U:Config n)(x:Site n)
    (w:List ActualMicroscopicRowsU01.Step):
    holonomy (mirrored μ U) x w=holonomy U (reverseSite μ x)
      (w.map (actualOldCloverMirrorLetter432 μ)):=by
  induction w generalizing x with
  | nil=>rfl
  | cons a w ih=>simp only [holonomy,List.map_cons,actualOldHolonomyMirrorRead432,
      ih,actualOldHolonomyMirrorMove432]

def actualOldCloverInverseLetter432(s:ActualMicroscopicRowsU01.Step):
    ActualMicroscopicRowsU01.Step:=(s.1,!s.2)

def actualOldCloverEnd432:(Site n)→List ActualMicroscopicRowsU01.Step→Site n
  | x,[]=>x
  | x,s::p=>actualOldCloverEnd432 (move x s) p

theorem actualOldCloverEndAppend432(x:Site n)(p q:List ActualMicroscopicRowsU01.Step):
    actualOldCloverEnd432 x (p++q)=actualOldCloverEnd432 (actualOldCloverEnd432 x p) q:=by
  induction p generalizing x with
  | nil=>rfl
  | cons s p ih=>simp [actualOldCloverEnd432,ih]

theorem actualOldHolonomyAppend432(U:Config n)(x:Site n)(p q:List ActualMicroscopicRowsU01.Step):
    holonomy U x (p++q)=holonomy U x p*holonomy U (actualOldCloverEnd432 x p) q:=by
  induction p generalizing x with
  | nil=>simp [holonomy,actualOldCloverEnd432]
  | cons s p ih=>simp [holonomy,actualOldCloverEnd432,ih,Matrix.mul_assoc]

theorem actualOldCloverInverseStepEnd432(x:Site n)(s:ActualMicroscopicRowsU01.Step):
    move (move x s) (actualOldCloverInverseLetter432 s)=x:=by
  rcases s with ⟨i,b⟩
  cases b <;> simp [move,actualOldCloverInverseLetter432,retreat_advance,actualOldAdvanceRetreat432]

theorem actualOldCloverInverseStepRead432(U:Config n)(x:Site n)(s:ActualMicroscopicRowsU01.Step):
    edge U (move x s) (actualOldCloverInverseLetter432 s)=star (edge U x s):=by
  rcases s with ⟨i,b⟩
  cases b <;> simp [edge,move,actualOldCloverInverseLetter432,retreat_advance,star_star]

theorem actualOldCloverReverseEndRead432(U:Config n)(x:Site n)(p:List ActualMicroscopicRowsU01.Step):
    actualOldCloverEnd432 (actualOldCloverEnd432 x p) (p.reverse.map actualOldCloverInverseLetter432)=x ∧
    holonomy U (actualOldCloverEnd432 x p) (p.reverse.map actualOldCloverInverseLetter432)=star (holonomy U x p):=by
  induction p generalizing x with
  | nil=>simp [actualOldCloverEnd432,holonomy]
  | cons a p ih=>
    obtain ⟨hend,hread⟩:=ih (move x a)
    simp only [actualOldCloverEnd432,List.reverse_cons,List.map_append,List.map_cons,List.map_nil,
      actualOldCloverEndAppend432,actualOldHolonomyAppend432,hend,hread,holonomy,
      actualOldCloverInverseStepEnd432,actualOldCloverInverseStepRead432,Matrix.mul_one,star_mul]

end
end XuGap
