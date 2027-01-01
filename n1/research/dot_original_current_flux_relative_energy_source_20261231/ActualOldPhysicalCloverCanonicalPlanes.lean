import LatticeGap.FilledWeightSevenHalvesDictionary
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing

/-! Literal old physical clover orientation. Reversing an entire
actual stored route conjugate-transposes its holonomy on the same
gauge field, including periodic wrap. Swapping clover axes
permutes all four reversed leaves. This is curvatureCoord in the
actual T_a=-iσ_a/2 basis, not a scale-free iPauli substitute. -/
noncomputable section
namespace XuGap.ActualMicroscopicRowsU01
open XuGap.ActualFiniteSU2OverlapU01
open scoped BigOperators Matrix
variable {n:ℕ}[NeZero n]

def oldReverseStep (s:Step):Step:=(s.1,!s.2)
def oldRouteEnd (x:Site n):List Step→Site n
  | []=>x
  | s::q=>oldRouteEnd (move x s) q
def oldReverseRoute (p:List Step):List Step:=p.reverse.map oldReverseStep

theorem oldAdvanceRetreat (x:Site n)(i:Fin 4):advance (retreat x i) i=x:=by
  rcases x with ⟨x0,x1,x2,x3⟩
  fin_cases i <;> simp [advance,retreat,sub_add_cancel]

theorem oldMoveReverse (x:Site n)(s:Step):move (move x s) (oldReverseStep s)=x:=by
  rcases s with ⟨i,b⟩
  cases b <;> simp [move,oldReverseStep,retreat_advance,oldAdvanceRetreat]

theorem oldEdgeReverse (U:Config n)(x:Site n)(s:Step):
    edge U (move x s) (oldReverseStep s)=star (edge U x s):=by
  rcases s with ⟨i,b⟩
  cases b <;> simp [edge,move,oldReverseStep,retreat_advance,oldAdvanceRetreat]

theorem oldRouteEndAppend (x:Site n)(p q:List Step):
    oldRouteEnd x (p++q)=oldRouteEnd (oldRouteEnd x p) q:=by
  induction p generalizing x with
  | nil=>rfl
  | cons s p ih=>simp only [List.cons_append,oldRouteEnd,ih]

theorem oldHolonomyAppend (U:Config n)(x:Site n)(p q:List Step):
    holonomy U x (p++q)=holonomy U x p*holonomy U (oldRouteEnd x p) q:=by
  induction p generalizing x with
  | nil=>simp [holonomy,oldRouteEnd]
  | cons s p ih=>simp [holonomy,oldRouteEnd,ih,mul_assoc]

theorem oldReverseRouteCons (s:Step)(p:List Step):
    oldReverseRoute (s::p)=oldReverseRoute p++[oldReverseStep s]:=by
  simp [oldReverseRoute,List.reverse_cons]

theorem oldRouteEndReverse (x:Site n)(p:List Step):
    oldRouteEnd (oldRouteEnd x p) (oldReverseRoute p)=x:=by
  induction p generalizing x with
  | nil=>rfl
  | cons s p ih=>
    rw [oldReverseRouteCons,oldRouteEndAppend,oldRouteEnd,ih]
    simp [oldRouteEnd,oldMoveReverse]

theorem oldHolonomyReverse (U:Config n)(x:Site n)(p:List Step):
    holonomy U (oldRouteEnd x p) (oldReverseRoute p)=star (holonomy U x p):=by
  induction p generalizing x with
  | nil=>simp [oldRouteEnd,oldReverseRoute,holonomy]
  | cons s p ih=>
    rw [oldReverseRouteCons,oldHolonomyAppend]
    simp only [oldRouteEnd,ih,oldRouteEndReverse,holonomy,mul_one,oldEdgeReverse,star_mul]

theorem oldMoveComm (x:Site n)(s t:Step):
    move (move x s) t=move (move x t) s:=by
  rcases s with ⟨i,b⟩
  rcases t with ⟨j,c⟩
  rcases x with ⟨x0,x1,x2,x3⟩
  cases b <;> cases c <;> fin_cases i <;> fin_cases j <;>
    simp [move,advance,retreat] <;> abel

theorem oldCloverLeafClosed (x:Site n)(ρ σ:Fin 4)(j:Fin 4):
    oldRouteEnd x (cloverLeaves ρ σ j)=x:=by
  fin_cases j <;>
    simp only [cloverLeaves,Matrix.cons_val_zero,Matrix.cons_val_succ,oldRouteEnd] <;>
    rw [oldMoveComm (move x _) _ _] <;>
    simp [move,retreat_advance,oldAdvanceRetreat]

/-- The physical swap of clover axes sends each leaf to reverse
of old index −j (0,3,2,1). -/
theorem oldSwappedCloverRoute (ρ σ j:Fin 4):
    cloverLeaves σ ρ j=oldReverseRoute (cloverLeaves ρ σ (-j)):=by
  fin_cases j <;> rfl

theorem oldCloverSwap (U:Config n)(x:Site n)(ρ σ:Fin 4):
    clover U x σ ρ= -clover U x ρ σ:=by
  have h (j:Fin 4):holonomy U x (cloverLeaves σ ρ j)=
      star (holonomy U x (cloverLeaves ρ σ (-j))) := by
    rw [oldSwappedCloverRoute,←oldHolonomyReverse U x]
    rw [oldCloverLeafClosed]
  unfold clover
  simp_rw [h,star_star,←neg_sub]
  rw [Finset.sum_neg_distrib,smul_neg]
  congr 1
  exact (Equiv.neg (Fin 4)).sum_comp _

theorem oldPhysicalCurvatureSwap (U:Config n)(x:Site n)(ρ σ:Fin 4)(c:Fin 3):
    curvatureCoord U x σ ρ c= -curvatureCoord U x ρ σ c:=by
  unfold curvatureCoord
  rw [oldCloverSwap,mul_neg]
  simp [traceReal]

theorem oldPhysicalCurvatureDiagonal (U:Config n)(x:Site n)(ρ:Fin 4)(c:Fin 3):
    curvatureCoord U x ρ ρ c=0:=by
  linarith [oldPhysicalCurvatureSwap U x ρ ρ c]

theorem oldGammaBivectorSwap (ρ σ:Fin 4):gammaBivector σ ρ= -gammaBivector ρ σ:=by
  unfold gammaBivector
  rw [←neg_sub,smul_neg]

end XuGap.ActualMicroscopicRowsU01
#print axioms XuGap.ActualMicroscopicRowsU01.oldPhysicalCurvatureSwap
