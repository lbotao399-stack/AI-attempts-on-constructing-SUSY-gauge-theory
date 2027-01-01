import ActualOldSharpNativePhysicalHopWordSource432

/-! Actual original fundamental clover path translation and
axis renaming using literal stored positive links and native
negative predecessor. These are the EXACT original
ActualMicroscopicRowsU01.holonomy and clover, not an adjoint
approximation. Source-only. -/
namespace XuGap
noncomputable section
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 SeaTranslations
open scoped Matrix BigOperators
variable {n:ℕ}[NeZero n]

theorem actualOldRetreatAdvanceComm432(x:Site n)(i j:Fin 4):
    retreat (advance x i) j=advance (retreat x j) i:=by
  fin_cases i <;> fin_cases j <;> simp [advance,retreat] <;> abel

theorem actualOldAdvanceRetreat432(x:Site n)(i:Fin 4):
    advance (retreat x i) i=x:=by
  fin_cases i <;> simp [advance,retreat]

theorem actualOldHolonomyStepMove432(x:Site n)(ν:Fin 4)(s:ActualMicroscopicRowsU01.Step):
    move (advance x ν) s=advance (move x s) ν:=by
  rcases s with ⟨i,b⟩
  cases b <;> simp [move,actualOldRetreatAdvanceComm432,advance_comm]

theorem actualOldHolonomyStepRead432(U:Config n)(x:Site n)(ν:Fin 4)(s:ActualMicroscopicRowsU01.Step):
    edge (step ν U) x s=edge U (advance x ν) s:=by
  rcases s with ⟨i,b⟩
  cases b <;> simp [edge,step,actualOldRetreatAdvanceComm432]

theorem actualOldHolonomyTranslate432(U:Config n)(ν:Fin 4)(x:Site n)
    (p:List ActualMicroscopicRowsU01.Step):
    holonomy (step ν U) x p=holonomy U (advance x ν) p:=by
  induction p generalizing x with
  | nil=>rfl
  | cons a p ih=>
    simp only [holonomy,actualOldHolonomyStepRead432,ih,actualOldHolonomyStepMove432]

def actualOldCloverAxisLetter432(p:Equiv.Perm (Fin 4))(s:ActualMicroscopicRowsU01.Step):
    ActualMicroscopicRowsU01.Step:=(p s.1,s.2)

theorem actualOldRelabelRetreat432(p:Equiv.Perm (Fin 4))(x:Site n)(i:Fin 4):
    relabel p (retreat x i)=retreat (relabel p x) (p i):=by
  rw [←retreat_advance (relabel p (retreat x i)) (p i),←relabel_step,actualOldAdvanceRetreat432]

theorem actualOldHolonomyRenameMove432(p:Equiv.Perm (Fin 4))(x:Site n)
    (s:ActualMicroscopicRowsU01.Step):
    relabel p (move x s)=move (relabel p x) (actualOldCloverAxisLetter432 p s):=by
  rcases s with ⟨i,b⟩
  cases b <;> simp [move,actualOldCloverAxisLetter432,relabel_step,actualOldRelabelRetreat432]

theorem actualOldHolonomyRenameRead432(p:Equiv.Perm (Fin 4))(U:Config n)(x:Site n)
    (s:ActualMicroscopicRowsU01.Step):
    edge (renameLinks p U) x s=edge U (relabel p x) (actualOldCloverAxisLetter432 p s):=by
  rcases s with ⟨i,b⟩
  cases b <;> simp [edge,renameLinks,actualOldCloverAxisLetter432,actualOldRelabelRetreat432]

theorem actualOldHolonomyRename432(p:Equiv.Perm (Fin 4))(U:Config n)(x:Site n)
    (w:List ActualMicroscopicRowsU01.Step):
    holonomy (renameLinks p U) x w=holonomy U (relabel p x) (w.map (actualOldCloverAxisLetter432 p)):=by
  induction w generalizing x with
  | nil=>rfl
  | cons a w ih=>
    simp only [holonomy,List.map_cons,actualOldHolonomyRenameRead432,ih,actualOldHolonomyRenameMove432]

theorem actualOldCloverTranslate432(U:Config n)(ν:Fin 4)(x:Site n)(i j:Fin 4):
    clover (step ν U) x i j=clover U (advance x ν) i j:=by
  simp only [clover,actualOldHolonomyTranslate432]

theorem actualOldCloverLeafRename432(p:Equiv.Perm (Fin 4))(i j:Fin 4)(l:Fin 4):
    (cloverLeaves i j l).map (actualOldCloverAxisLetter432 p)=cloverLeaves (p i) (p j) l:=by
  fin_cases l <;> rfl

theorem actualOldCloverRename432(p:Equiv.Perm (Fin 4))(U:Config n)(x:Site n)(i j:Fin 4):
    clover (renameLinks p U) x i j=clover U (relabel p x) (p i) (p j):=by
  simp only [clover,actualOldHolonomyRename432,actualOldCloverLeafRename432]

end
end XuGap
