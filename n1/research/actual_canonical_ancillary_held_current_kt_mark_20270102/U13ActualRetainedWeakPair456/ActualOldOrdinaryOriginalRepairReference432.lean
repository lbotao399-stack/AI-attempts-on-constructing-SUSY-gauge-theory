import OriginalActualRepairedGaugeFrameRebound851
import OriginalActualRepairClippedField851
import Mathlib.Tactic

/-! Original Repair(1) actual cell rule, conditional on the finite
instruction cell complex and its genuine boundary-extension fitting
frames. Passing cells retain raw links, failed cells use pure gauge
differences on assigned links. The output cap is derived from the
same full cell fit, not supplied as an independent U_* hypothesis. -/
namespace XuGap.ActualRepairReferenceCell851
open ActualFiniteSU2OverlapU01 ActualU1GaugeAdmissionU01
 ActualRepairPathCompatibility851 ActualRepairedGaugeFrame851
 ActualNativeCurvatureChord851 ActualRepairClippedField851 ActualNativeQuaternionChord851
noncomputable section
variable {n:ℕ}[NeZero n] {Cell:Type}

structure CellComplex where
  owns:Link n→Cell
  closure:Cell→Finset (Link n)
  ownedMem:∀ e,e∈closure (owns e)
  lowerClosure:∀ c e,e∈closure c→closure (owns e)⊆closure c
  faceCell:Site n→Fin 4→Fin 4→Cell
  faceWhole:∀x j i, (x,j)∈closure (faceCell x j i) ∧
    (advance x j,i)∈closure (faceCell x j i) ∧
    (advance x i,j)∈closure (faceCell x j i) ∧
    (x,i)∈closure (faceCell x j i)

variable (C:CellComplex (n := n) (Cell := Cell))

def fit (U:Config n)(c:Cell)(g:Site n→SU2)(a:ℝ):Prop:=
  ∀e∈C.closure c,chord (g e.1 * U e * (g (advance e.1 e.2))⁻¹)≤a

def passes (U:Config n)(c:Cell)(a:ℝ):Prop:=∃g,fit C U c g a

theorem passOwner (U:Config n)(c:Cell)(a:ℝ)(h:passes C U c a)
    (e:Link n)(he:e∈C.closure c):passes C U (C.owns e) a:=by
  obtain ⟨g,hg⟩:=h
  exact ⟨g,fun l hl=>hg l (C.lowerClosure c e he hl)⟩

def repairedReference (U:Config n)(a:ℝ)(g:Cell→Site n→SU2):Config n:=by
  classical
  exact fun e=>if passes C U (C.owns e) a then U e
    else (g (C.owns e) e.1)⁻¹ * g (C.owns e) (advance e.1 e.2)

theorem passingCellRaw (U:Config n)(a:ℝ)(g:Cell→Site n→SU2)(c:Cell)
    (h:passes C U c a)(e:Link n)(he:e∈C.closure c):
    repairedReference C U a g e=U e:=by
  classical
  unfold repairedReference
  rw [if_pos (passOwner C U c a h e he)]


/-- Same literal original reference with the actual held Haar frame
and its inverse. Passing owner remains the original raw link. -/
def actualOldOrdinaryOriginalReferenceUndo432(U:Config n)(a:ℝ)(g:Cell→Site n→SU2)(frame:Site n→SU2):Config n:=
  gaugeFrame (fun x=>(frame x)⁻¹) (repairedReference C (gaugeFrame frame U) a g)

theorem actualOldOrdinaryOriginalReferenceUndoPassing432(U:Config n)(a:ℝ)(g:Cell→Site n→SU2)(frame:Site n→SU2)
    (c:Cell)(h:passes C (gaugeFrame frame U) c a)(e:Link n)(he:e∈C.closure c):
    actualOldOrdinaryOriginalReferenceUndo432 C U a g frame e=U e:=by
  change (frame e.1)⁻¹*repairedReference C (gaugeFrame frame U) a g e*((frame (advance e.1 e.2))⁻¹)⁻¹=U e
  rw [passingCellRaw C (gaugeFrame frame U) a g c h e he]
  unfold gaugeFrame
  group
end
end XuGap.ActualRepairReferenceCell851
#print axioms XuGap.ActualRepairReferenceCell851.passOwner
#print axioms XuGap.ActualRepairReferenceCell851.passingCellRaw
#print axioms XuGap.ActualRepairReferenceCell851.actualOldOrdinaryOriginalReferenceUndoPassing432
