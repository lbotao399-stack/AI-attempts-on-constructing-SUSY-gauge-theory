import ActualPhysicalStationaryFrame432
import OriginalActualFrameFlatPairHessianCompleted851
import Mathlib.Analysis.Calculus.Deriv.Basic

/-! Actual finite frame source: complete literal stored link reads of
the preliminary and pair paths, true endpoint/inverse placement
certificate, and no dependence on full ambient input coordinates
outside those reads. Source only. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
 XuGap.ActualNativePathEdit948 XuGap.ActualNativeSignedPathStokes948
 XuGap.ActualNativeGroupedPathPrice851 XuGap.ActualPhysicalFlatSymbolEntry851
 XuGap.ActualFrameCompletedProjector851
open scoped BigOperators Matrix
variable {n:ℕ}[NeZero n]

theorem actualFrameStepInputRead (Ubar:Config n)(a b:ActualFrameInput n)(x:Site n)(s:Step)
    (h:∀c,a (stepStoredLink x s,c)=b (stepStoredLink x s,c)):
    actualFrameStepMatrix Ubar a x s=actualFrameStepMatrix Ubar b x s:=by
  cases s with
  | inl j=>
    have he:(fun c=>a ((x,j),c))=(fun c=>b ((x,j),c)):=by
      funext c; exact h c
    simp [actualFrameStepMatrix,he]
  | inr j=>
    have he:(fun c=>-a ((retreat x j,j),c))=(fun c=>-b ((retreat x j,j),c)):=by
      funext c; exact congrArg Neg.neg (h c)
    simp [actualFrameStepMatrix,he]

theorem actualFramePathInputReads (Ubar:Config n)(a b:ActualFrameInput n)(x:Site n)(p:List Step)
    (h:∀l∈actualRouteReads x p,∀c,a (l,c)=b (l,c)):
    actualFramePathMatrix Ubar a x p=actualFramePathMatrix Ubar b x p:=by
  induction p generalizing x with
  | nil=>rfl
  | cons s p ih=>
    simp only [actualFramePathMatrix,actualRouteReads] at h ⊢
    rw [actualFrameStepInputRead Ubar a b x s (fun c=>h _ (by simp) c),
      ih _ (fun l hl c=>h l (List.mem_cons_of_mem _ hl) c)]

variable {I J:Type}[Fintype I][Nonempty I][DecidableEq I][Fintype J]
variable (W:ActualFramePairRoutes n I J)

/-- Actual path table must come from true selected chart, with
physical endpoints and complete reverse-order weighting. This
certificate is geometric and independent of numeric coefficients. -/
structure ActualFrameRouteCertificate where
  preliminaryEnds:∀x,endSigned W.root (W.preliminary x)=W.site x
  pairEnds:∀x u o,endSigned (W.site x) (W.pair x u o)=W.site u
  reversePair:J≃J
  reversePaths:∀x u o,W.pair u x (reversePair o)=reverseGaugeRoute (W.pair x u o)
  selfPaths:∀x o,W.pair x x o=[]
  weightReverse:∀o,W.weight (reversePair o)=W.weight o
  weightNonneg:∀o,0≤W.weight o
  weightNormalized:∑o,W.weight o=1

def actualFramePairReadLinks (x u:I)(o:J):Finset (Link n):=
  (actualRouteReads W.root (W.preliminary x)).toFinset∪
  (actualRouteReads (W.site x) (W.pair x u o)).toFinset∪
  (actualRouteReads (endSigned W.root (W.preliminary u))
    (reverseGaugeRoute (W.preliminary u))).toFinset

def actualFrameFullReadLinks :Finset (Link n):=
  Finset.univ.biUnion (fun x:I=>Finset.univ.biUnion (fun u:I=>
    Finset.univ.biUnion (actualFramePairReadLinks W x u)))

theorem actualFrameFullReadContains (x u:I)(o:J):
    actualFramePairReadLinks W x u o⊆actualFrameFullReadLinks W:=by
  classical
  intro l hl
  exact Finset.mem_biUnion.mpr ⟨x,Finset.mem_univ _,Finset.mem_biUnion.mpr
    ⟨u,Finset.mem_univ _,Finset.mem_biUnion.mpr ⟨o,Finset.mem_univ _,hl⟩⟩⟩

theorem actualFramePairInputReads (Ubar:Config n)(a b:ActualFrameInput n)(x u:I)(o:J)
    (h:∀l∈actualFramePairReadLinks W x u o,∀c,a (l,c)=b (l,c)):
    actualFramePairMatrix Ubar W a x u o=actualFramePairMatrix Ubar W b x u o:=by
  unfold actualFramePairMatrix
  have h0:=actualFramePathInputReads Ubar a b W.root (W.preliminary x)
    (fun l hl c=>h l (by simp [actualFramePairReadLinks,hl]) c)
  have h1:=actualFramePathInputReads Ubar a b (W.site x) (W.pair x u o)
    (fun l hl c=>h l (by simp [actualFramePairReadLinks,hl]) c)
  have h2:=actualFramePathInputReads Ubar a b (endSigned W.root (W.preliminary u))
    (reverseGaugeRoute (W.preliminary u)) (fun l hl c=>h l (by simp [actualFramePairReadLinks,hl]) c)
  rw [h0,h1,h2]

theorem actualFrameObjectiveInputReads (Ubar:Config n)(a b:ActualFrameInput n)(z:FrameVec I)
    (h:∀l∈actualFrameFullReadLinks W,∀c,a (l,c)=b (l,c)):
    actualFrameObjective Ubar W a z=actualFrameObjective Ubar W b z:=by
  unfold actualFrameObjective
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro o _
  rw [actualFramePairInputReads W Ubar a b x u o
    (fun l hl c=>h l (actualFrameFullReadContains W x u o hl) c)]

/-- Exact entire Y equality across inputs agreeing on true complete
frame read union. Gradient in z is of identical scalar functions;
no ambient input link absent from this finite table can contribute. -/
theorem actualFrameYInputReads (Ubar:Config n)(a b:ActualFrameInput n)(z:FrameVec I)
    (h:∀l∈actualFrameFullReadLinks W,∀c,a (l,c)=b (l,c)):
    actualFrameY Ubar W a z=actualFrameY Ubar W b z:=by
  have he:(fun z'=>actualFrameObjective Ubar W a z')=(fun z'=>actualFrameObjective Ubar W b z'):=by
    funext z'
    exact actualFrameObjectiveInputReads W Ubar a b z' h
  unfold actualFrameY actualFrameGradient
  rw [he]

theorem actualFrameOutsideInputLine (Ubar:Config n)(a:ActualFrameInput n)(z:FrameVec I)
    (l:Link n)(c:Fin 3)(hl:l∉actualFrameFullReadLinks W):
    (fun t:ℝ=>actualFrameY Ubar W (a+t • Pi.single (l,c) 1) z)=
      fun _=>actualFrameY Ubar W a z:=by
  classical
  funext t
  apply actualFrameYInputReads W Ubar _ a z
  intro q hq d
  have hne:(q,d)≠(l,c):=by
    intro he
    have heq:q=l:=congrArg Prod.fst he
    exact hl (heq ▸ hq)
  simp [Pi.single_apply,hne,Ne.symm hne]

/-- Exact zero column under actual directional chain-rule statement
from the protected differentiable Y. Constancy above is global in
the absent coordinate; no bound proportional to ambient lattice. -/
theorem actualFrameInputDerivativeOutside (Ubar:Config n)(a:ActualFrameInput n)(z:FrameVec I)
    (l:Link n)(c:Fin 3)(hl:l∉actualFrameFullReadLinks W)
    (hdir:HasDerivAt (fun t:ℝ=>actualFrameY Ubar W (a+t • Pi.single (l,c) 1) z)
      (fderiv ℝ (fun a'=>actualFrameY Ubar W a' z) a (Pi.single (l,c) 1)) 0)
    (i:FrameSlot I):actualFrameInputDerivative Ubar W a z i (l,c)=0:=by
  rw [actualFrameOutsideInputLine W Ubar a z l c hl] at hdir
  have hz:=hdir.unique (hasDerivAt_const (0:ℝ) (actualFrameY Ubar W a z))
  exact congrFun hz i

#print axioms actualFramePathInputReads
#print axioms actualFrameYInputReads
#print axioms actualFrameOutsideInputLine
#print axioms actualFrameInputDerivativeOutside
end Step17Source.Occupied.HardTwo
