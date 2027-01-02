import ActualOldPhysicalReadClosureCore432
import OriginalActualRepairCompactAngle851
namespace XuGap.ActualRepairReferenceCell851
open ActualFiniteSU2OverlapU01 ActualNativeCurvatureChord851
noncomputable section
variable {n:ℕ}[NeZero n] {Cell:Type}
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


end
end XuGap.ActualRepairReferenceCell851
namespace XuGap.ActualRepairReferenceSchedule851
open ActualFiniteSU2OverlapU01 ActualNativeCurvatureChord851 ActualRepairReferenceCell851
noncomputable section
variable {n:ℕ}[NeZero n] {Cell:Type}
variable (C:CellComplex (n:=n) (Cell:=Cell))
abbrev Frames (n:ℕ)(Cell:Type):=Cell→Site n→SU2

def boundaryFit (V:Config n)(c:Cell)(g:Site n→SU2)(R:ℝ):Prop:=
  ∀e∈C.closure c,C.owns e≠c→chord (g e.1*V e*(g (advance e.1 e.2))⁻¹)≤R

def firstFit (V:Config n)(c:Cell)(R:ℝ):List (Site n→SU2)→Site n→SU2
  | []=>fun _=>1
  | f::l=>@ite (Site n→SU2) (boundaryFit C V c f R) (Classical.propDecidable _) f (firstFit V c R l)

def updateRank (U:Config n)(a:ℝ)(R:ℕ→ℝ)(rank:Cell→ℕ)(net:Cell→List (Site n→SU2))
    (k:ℕ)(g:Frames n Cell):Frames n Cell:=
  fun c=>if rank c=k then firstFit C (repairedReference C U a g) c (R k) (net c) else g c

def scheduleFrames (U:Config n)(a:ℝ)(R:ℕ→ℝ)(rank:Cell→ℕ)(net:Cell→List (Site n→SU2)):
    ℕ→Frames n Cell
  | 0=>fun _ _=>1
  | k+1=>updateRank C U a R rank net k (scheduleFrames U a R rank net k)


end
end XuGap.ActualRepairReferenceSchedule851
namespace XuGap.ActualRepairReferenceGenerated851
open ActualFiniteSU2OverlapU01 ActualRepairReferenceCell851 ActualRepairReferenceSchedule851
noncomputable section
variable {n:ℕ}[NeZero n] {Cell:Type}
variable (C:CellComplex (n:=n) (Cell:=Cell))
def generatedReference (U:Config n)(a:ℝ)(R:ℕ→ℝ)(rank:Cell→ℕ)
    (net:Cell→List (Site n→SU2))(K:ℕ):Config n:=
  repairedReference C U a (scheduleFrames C U a R rank net K)


end
end XuGap.ActualRepairReferenceGenerated851
