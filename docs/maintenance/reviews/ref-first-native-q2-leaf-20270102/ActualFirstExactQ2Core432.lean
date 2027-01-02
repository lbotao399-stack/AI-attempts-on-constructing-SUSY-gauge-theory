import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega

/-! Isolated exact literal physical path/reference leaf.  Site,
Link, positive advance/predecessor, ordered signed steps, path
order and the J-fold offset are copied from original native
sources in a distinct namespace to permit standalone elaboration
without the missing monolithic donor modules.  No physical parser,
full graph or opaque native K2 adapter asserted by this leaf. -/
noncomputable section
namespace ActualFirstExactQ2Core432
open scoped BigOperators

abbrev Site (n:ℕ):=Fin n×Fin n×Fin n×Fin n
abbrev Link (n:ℕ):=Site n×Fin 4
abbrev Step:=Sum (Fin 4) (Fin 4)
abbrev Cochain (n:ℕ):=Link n→ℝ
abbrev ColorCochain (n:ℕ):=Fin 3→Cochain n
abbrev Lie3:=Fin 3→ℝ
abbrev FrameOrder:=Equiv.Perm (Fin 4)
abbrev LiftVector:=Fin 4→ℤ

variable {n:ℕ}[NeZero n]
def advance (x:Site n)(μ:Fin 4):Site n:=
  (if μ=0 then x.1+1 else x.1,
   if μ=1 then x.2.1+1 else x.2.1,
   if μ=2 then x.2.2.1+1 else x.2.2.1,
   if μ=3 then x.2.2.2+1 else x.2.2.2)
def retreat (x:Site n)(μ:Fin 4):Site n:=
  (if μ=0 then x.1-1 else x.1,
   if μ=1 then x.2.1-1 else x.2.1,
   if μ=2 then x.2.2.1-1 else x.2.2.1,
   if μ=3 then x.2.2.2-1 else x.2.2.2)
def stepEnd (x:Site n):Step→Site n
  | .inl j=>advance x j
  | .inr j=>retreat x j
def stepVal (a:Cochain n)(x:Site n):Step→ℝ
  | .inl j=>a (x,j)
  | .inr j=>-a (retreat x j,j)
def endSigned (x:Site n):List Step→Site n
  | []=>x
  | s::p=>endSigned (stepEnd x s) p
def sumSigned (a:Cochain n)(x:Site n):List Step→ℝ
  | []=>0
  | s::p=>stepVal a x s+sumSigned a (stepEnd x s) p

def colorBracket (a b:Lie3):Lie3 :=
  ![-2*(a 1*b 2-a 2*b 1),-2*(a 2*b 0-a 0*b 2),-2*(a 0*b 1-a 1*b 0)]

theorem bracket_add_left (a b c:Lie3):
    colorBracket (a+b) c=colorBracket a c+colorBracket b c:=by
  funext i
  fin_cases i <;> simp [colorBracket,Pi.add_apply] <;> ring

theorem bracket_add_right (a b c:Lie3):
    colorBracket a (b+c)=colorBracket a b+colorBracket a c:=by
  funext i
  fin_cases i <;> simp [colorBracket,Pi.add_apply] <;> ring

theorem bracket_zero_left (a:Lie3):colorBracket 0 a=0:=by
  funext i
  fin_cases i <;> simp [colorBracket]

theorem bracket_self (a:Lie3):colorBracket a a=0:=by
  funext i
  fin_cases i <;> simp [colorBracket] <;> ring

def pathOne (A:ColorCochain n)(x:Site n)(p:List Step):Lie3 :=
  fun c=>sumSigned (A c) x p
def stepColor (A:ColorCochain n)(x:Site n)(s:Step):Lie3 :=
  fun c=>stepVal (A c) x s
def pathTwo (A B:ColorCochain n)(x:Site n):List Step→Lie3
  | []=>0
  | s::p=>stepColor B x s+pathTwo A B (stepEnd x s) p+
      (1/2:ℝ) • colorBracket (stepColor A x s) (pathOne A (stepEnd x s) p)

theorem pathOne_cons (A:ColorCochain n)(x:Site n)(s:Step)(p:List Step):
    pathOne A x (s::p)=stepColor A x s+pathOne A (stepEnd x s) p:=rfl

theorem pathOne_append (A:ColorCochain n)(x:Site n)(p q:List Step):
    pathOne A x (p++q)=pathOne A x p+pathOne A (endSigned x p) q:=by
  induction p generalizing x with
  | nil=>
    have h:pathOne A x []=0:=rfl
    simp [h,endSigned]
  | cons s p ih=>
    simp only [List.cons_append,pathOne_cons,endSigned,ih]
    abel

/-- Exact ordered BCH degree-two concatenation, the same literal
hard two-child source when p,q each have length one. -/
theorem pathTwo_append (A B:ColorCochain n)(x:Site n)(p q:List Step):
    pathTwo A B x (p++q)=pathTwo A B x p+pathTwo A B (endSigned x p) q+
      (1/2:ℝ) • colorBracket (pathOne A x p) (pathOne A (endSigned x p) q):=by
  induction p generalizing x with
  | nil=>
    have h:pathOne A x []=0:=rfl
    simp [h,pathTwo,endSigned,bracket_zero_left]
    funext i
    simp [Pi.smul_apply,smul_eq_mul]
  | cons s p ih=>
    simp only [List.cons_append,pathTwo,endSigned,pathOne_cons,pathOne_append,
      ih,bracket_add_left,bracket_add_right]
    funext i
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring

/-- Exact ordered offset type and weights from the original
ActualFirstVariableBox432 definition. -/
abbrev OffsetChoice (L J:ℕ):=Fin J→Fin 4→Fin L
def offset (L J:ℕ)(d:OffsetChoice L J):LiftVector:=
  fun i=>∑j:Fin J, (((d j i).val:ℤ)-(((L-1)/2:ℕ):ℤ))
def patchHalf (L J:ℕ):ℕ:=(J+3)*L
def patchSide (L J:ℕ):ℕ:=2*patchHalf L J+1
abbrev PatchSlot (L J:ℕ):=Fin 4→Fin (patchSide L J)
def patchLift (L J:ℕ)(x:PatchSlot L J):LiftVector:=
  fun i=>((x i).val:ℤ)-(patchHalf L J:ℤ)
def patchRoot (L J:ℕ):PatchSlot L J:=
  fun _=>⟨patchHalf L J,by unfold patchSide;omega⟩
theorem patchRoot_lift (L J:ℕ):patchLift L J (patchRoot L J)=0:=by
  funext i
  simp [patchLift,patchRoot]
theorem patchLift_injective (L J:ℕ):Function.Injective (patchLift L J):=by
  intro x y h
  funext i
  apply Fin.ext
  have hi:=congrFun h i
  simp only [patchLift] at hi
  omega
theorem boxWeight (L J:ℕ)(hL:0<L):
    (∑_d:OffsetChoice L J,(1:ℝ)/(L:ℝ)^(4*J))=1:=by
  have hc:Fintype.card (OffsetChoice L J)=L^(4*J):=by
    simp [OffsetChoice,Fintype.card_fun,pow_mul]
  simp [hc,show (L:ℝ)≠0 by exact_mod_cast (Nat.ne_of_gt hL)]

variable {I O:Type}[Fintype I][Fintype O]
/-- Uniform full ordered pair frame response, exact physical
absolute mean-zero log coefficients. -/
structure FrameRoutes (n:ℕ)(I O:Type) where
  site:I→Site n
  pair:I→I→O→List Step
  weight:O→ℝ

def frameOne (W:FrameRoutes n I O)(A:ColorCochain n)(x:I):Lie3 :=
  fun c=>-(∑y:I,∑o:O,W.weight o*sumSigned (A c) (W.site x) (W.pair x y o))/(Fintype.card I:ℝ)
def frameTwo (W:FrameRoutes n I O)(A B:ColorCochain n)(x:I):Lie3 :=
  fun c=>-(∑y:I,∑o:O,W.weight o*
    (pathTwo A B (W.site x) (W.pair x y o) c-
      (1/2:ℝ)*colorBracket (pathOne A (W.site x) (W.pair x y o))
        (frameOne W A y) c))/(Fintype.card I:ℝ)
def rootOne (W:FrameRoutes n I O)(A:ColorCochain n)(r x:I):Lie3 :=
  frameOne W A x-frameOne W A r
def rootTwo (W:FrameRoutes n I O)(A B:ColorCochain n)(r x:I):Lie3 :=
  frameTwo W A B x-frameTwo W A B r-
    (1/2:ℝ) • colorBracket (frameOne W A r) (frameOne W A x)

theorem rootOne_zero (W:FrameRoutes n I O)(A:ColorCochain n)(r:I):
    rootOne W A r r=0:=by simp [rootOne]
theorem rootTwo_zero (W:FrameRoutes n I O)(A B:ColorCochain n)(r:I):
    rootTwo W A B r r=0:=by
  simp [rootTwo,bracket_self]
  funext i
  simp [Pi.smul_apply,smul_eq_mul]

def connectorOne (uL p uR:Lie3):Lie3:=uL+p-uR
def connectorTwo (uL p uR vL q vR:Lie3):Lie3:=
  vL+q-vR+(1/2:ℝ) •
    (colorBracket uL p-colorBracket uL uR-colorBracket p uR)

end ActualFirstExactQ2Core432

#print axioms ActualFirstExactQ2Core432.pathOne_append
#print axioms ActualFirstExactQ2Core432.pathTwo_append
#print axioms ActualFirstExactQ2Core432.patchRoot_lift
#print axioms ActualFirstExactQ2Core432.patchLift_injective
#print axioms ActualFirstExactQ2Core432.boxWeight
#print axioms ActualFirstExactQ2Core432.rootTwo_zero
