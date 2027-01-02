import OriginalActualRepairCompactAngle851
import ActualOldNativeHeldPairCore432
import ActualOldNativePhysicalPrimitiveContinuous432
import OriginalActualReplicaParent851
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Tactic.FunProp
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualRepairCompactAngle851
  XuGap.ActualNativeCurvatureChord851 MeasureTheory
open scoped Matrix
noncomputable section

theorem actualOldNativeFundamentalContinuous432:Continuous (fundamental:SU2→Mat2):=by
  unfold fundamental XuGap.ActualSU2HaarU01.mat
  exact continuous_subtype_val.comp continuous_subtype_val

theorem actualOldNativeCompactClipMeasurable432(d0:ℝ)(χ:ℝ→ℝ)(hχ:Measurable χ):
    Measurable (fun u:SU2=>compactClip u d0 χ):=by
  letI : MeasurableSpace Mat2 := inferInstanceAs (MeasurableSpace (Fin 2→Fin 2→ℂ))
  letI : BorelSpace Mat2 := inferInstanceAs (BorelSpace (Fin 2→Fin 2→ℂ))
  have hfund:=actualOldNativeFundamentalContinuous432
  have he:MeasurableEmbedding (fundamental:SU2→Mat2):=
    (hfund.isClosedEmbedding XuGap.ActualSU2HaarU01.mat_injective).measurableEmbedding
  apply he.measurable_comp_iff.mp
  have hch:Continuous chord:=by
    unfold chord traceReal fundamental XuGap.ActualSU2HaarU01.mat
    fun_prop
  have hA:Continuous angle:=by
    unfold angle
    exact Real.continuous_arccos.comp (Complex.continuous_re.comp
      ((continuous_apply (0:Fin 2)).comp ((continuous_apply (0:Fin 2)).comp hfund)))
  let t:=fun u:SU2=>χ (chord u^2/d0^2)
  have ht:Measurable t:=hχ.comp ((hch.measurable.pow_const (2:ℕ)).div_const _)
  have hta:=ht.mul hA.measurable
  have hs:Measurable (fun u:SU2=>angleScale u (t u)):=by
    unfold angleScale
    exact (Real.continuous_sin.measurable.comp hta).div (Real.continuous_sin.measurable.comp hA.measurable)
  have hq (i j:Fin 2):Measurable (fun u:SU2=>fundamental u i j):=
    (((continuous_apply j).comp ((continuous_apply i).comp hfund))).measurable
  let a:=fun u:SU2=>Real.cos (t u*angle u)
  let b:=fun u:SU2=>angleScale u (t u)*(fundamental u 0 0).im
  let c:=fun u:SU2=>angleScale u (t u)*(fundamental u 0 1).re
  let d:=fun u:SU2=>angleScale u (t u)*(fundamental u 0 1).im
  have ha:Measurable a:=Real.continuous_cos.measurable.comp hta
  have hb:Measurable b:=hs.mul (Complex.continuous_im.measurable.comp (hq 0 0))
  have hc:Measurable c:=hs.mul (Complex.continuous_re.measurable.comp (hq 0 1))
  have hd:Measurable d:=hs.mul (Complex.continuous_im.measurable.comp (hq 0 1))
  have hqa:Measurable (fun u:SU2=>quat (a u) (b u) (c u) (d u)):=by
    apply measurable_pi_lambda
    intro i
    apply measurable_pi_lambda
    intro j
    fin_cases i <;> fin_cases j
    · exact (Complex.continuous_ofReal.measurable.comp ha).add ((Complex.continuous_ofReal.measurable.comp hb).mul_const _)
    · exact (Complex.continuous_ofReal.measurable.comp hc).add ((Complex.continuous_ofReal.measurable.comp hd).mul_const _)
    · exact (Complex.continuous_ofReal.measurable.comp hc).neg.add ((Complex.continuous_ofReal.measurable.comp hd).mul_const _)
    · exact (Complex.continuous_ofReal.measurable.comp ha).sub ((Complex.continuous_ofReal.measurable.comp hb).mul_const _)
  let S: Set SU2:={u|0<chord u ∧ chord u<2*d0 ∧ d0<1}
  have hS:MeasurableSet S:=(measurableSet_lt measurable_const hch.measurable).inter
    ((measurableSet_lt hch.measurable measurable_const).inter (MeasurableSet.const _))
  have hEq: fundamental ∘ (fun u:SU2=>compactClip u d0 χ) =
      S.piecewise (fun u=>quat (a u) (b u) (c u) (d u)) (fun _=>fundamental 1):=by
    funext u
    change fundamental (compactClip u d0 χ)=_
    by_cases h: u∈S
    · rw [Set.piecewise_eq_of_mem S _ _ h]
      unfold compactClip
      have hh:0<chord u ∧ chord u<2*d0 ∧ d0<1:=h
      rw [dif_pos hh,anglePath,unitQuat_fund]
    · rw [Set.piecewise_eq_of_notMem S _ _ h]
      unfold compactClip
      have hh:¬(0<chord u ∧ chord u<2*d0 ∧ d0<1):=h
      rw [dif_neg hh]
  rw [hEq]
  exact hqa.piecewise hS measurable_const
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeCompactClipMeasurable432

namespace XuGap.ActualRepairedGaugeFrame851
open XuGap.ActualFiniteSU2OverlapU01
noncomputable section
variable {n:ℕ}[NeZero n]
def gaugeFrame (g:Site n→SU2)(U:Config n):Config n:=
  fun e=>g e.1 * U e * (g (advance e.1 e.2))⁻¹
end
end XuGap.ActualRepairedGaugeFrame851
namespace XuGap.ActualRepairClippedField851
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualRepairCompactAngle851
noncomputable section
variable {n:ℕ}[NeZero n]
def clippedField (V R:Config n)(d0:ℝ)(χ:ℝ→ℝ):Config n:=
  fun l=>compactClip (V l*(R l)⁻¹) d0 χ * R l
end
end XuGap.ActualRepairClippedField851
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualRepairCompactAngle851
  XuGap.ActualRepairedGaugeFrame851 XuGap.ActualRepairClippedField851 MeasureTheory
noncomputable section
variable {Z:Type}[MeasurableSpace Z]{n:ℕ}[NeZero n]
theorem actualOldNativeGaugeFrameMeasurable432(g:Z→Site n→SU2)(U:Z→Config n)
    (hg:Measurable g)(hU:Measurable U):Measurable (fun z=>gaugeFrame (g z) (U z)):=by
  apply measurable_pi_lambda
  intro e
  exact (((measurable_pi_apply e.1).comp hg).mul ((measurable_pi_apply e).comp hU)).mul
    (((measurable_pi_apply (advance e.1 e.2)).comp hg).inv)
theorem actualOldNativeClippedFieldMeasurable432(U V:Z→Config n)
    (hU:Measurable U)(hV:Measurable V)(d0:ℝ)(χ:ℝ→ℝ)(hχ:Measurable χ):
    Measurable (fun z=>clippedField (U z) (V z) d0 χ):=by
  apply measurable_pi_lambda
  intro e
  let hu:Measurable (fun z=>U z e):=(measurable_pi_apply e).comp hU
  let hv:Measurable (fun z=>V z e):=(measurable_pi_apply e).comp hV
  exact ((actualOldNativeCompactClipMeasurable432 d0 χ hχ).comp (hu.mul hv.inv)).mul hv
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeGaugeFrameMeasurable432
#print axioms Step17Source.Occupied.Marked.actualOldNativeClippedFieldMeasurable432

namespace XuGap.ActualRepairReferenceCell851
open ActualFiniteSU2OverlapU01 ActualNativeCurvatureChord851
noncomputable section
variable {n:ℕ}[NeZero n] {Cell:Type}
structure CellComplex where
  owns:Link n→Cell
  closure:Cell→Finset (Link n)
  ownedMem:∀ e,e∈closure (owns e)
  lowerClosure:∀ c e,e∈closure c→closure (owns e)⊆closure c
  faceCell:Site n→Fin 4→Fin 4→Cell
  faceWhole:∀x j i,j≠i→ (x,j)∈closure (faceCell x j i) ∧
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
namespace XuGap.ActualRepairReferenceMeasurable851
open ActualFiniteSU2OverlapU01 ActualU1GaugeAdmissionU01 ActualNativeCurvatureChord851
 ActualRepairReferenceCell851 ActualRepairReferenceSchedule851
open Set
noncomputable section
variable {n:ℕ}[NeZero n] {Cell:Type}

theorem chordContinuous:Continuous chord:=by
  unfold chord traceReal fundamental ActualSU2HaarU01.mat
  fun_prop

theorem fitClosed (C:CellComplex (n:=n) (Cell:=Cell))(c:Cell)(a:ℝ):
    IsClosed {x:Config n×(Site n→SU2) | fit C x.1 c x.2 a}:=by
  let E:={e:Link n // e∈C.closure c}
  have hset:{x:Config n×(Site n→SU2) | fit C x.1 c x.2 a} =
    ⋂ e:E,{x:Config n×(Site n→SU2) |
      chord (x.2 e.val.1 * x.1 e.val * (x.2 (advance e.val.1 e.val.2))⁻¹)≤a}:=by
    ext x
    simp [fit,E]
  rw [hset]
  apply isClosed_iInter
  intro e
  apply isClosed_le _ continuous_const
  apply chordContinuous.comp
  fun_prop

theorem passesClosed (C:CellComplex (n:=n) (Cell:=Cell))(c:Cell)(a:ℝ):
    IsClosed {U:Config n | passes C U c a}:=by
  have hset:{U:Config n | passes C U c a}=
      Prod.fst '' {x:Config n×(Site n→SU2) | fit C x.1 c x.2 a}:=by
    ext U
    constructor
    · rintro ⟨g,hg⟩
      exact ⟨(U,g),hg,rfl⟩
    · rintro ⟨⟨V,g⟩,hf,rfl⟩
      exact ⟨g,hf⟩
  rw [hset]
  exact isClosedMap_fst_of_compactSpace _ (fitClosed C c a)

theorem boundaryClosed (C:CellComplex (n:=n) (Cell:=Cell))(c:Cell)(a:ℝ)(f:Site n→SU2):
    IsClosed {U:Config n | boundaryFit C U c f a}:=by
  let E:={e:Link n // e∈C.closure c ∧ C.owns e≠c}
  have hset:{U:Config n | boundaryFit C U c f a} =
      ⋂ e:E,{U:Config n|chord (f e.val.1 * U e.val * (f (advance e.val.1 e.val.2))⁻¹)≤a}:=by
    ext U
    simp [boundaryFit,E]
  rw [hset]
  apply isClosed_iInter
  intro e
  apply isClosed_le _ continuous_const
  apply chordContinuous.comp
  fun_prop

theorem firstFitMeasurable (C:CellComplex (n:=n) (Cell:=Cell))(c:Cell)(R:ℝ)
    (l:List (Site n→SU2)):
    Measurable (fun U:Config n=>firstFit C U c R l):=by
  classical
  induction l with
  | nil=>exact measurable_const
  | cons f l ih=>
    change Measurable (fun U:Config n=>@ite _ (boundaryFit C U c f R)
      (Classical.propDecidable _) f (firstFit C U c R l))
    exact measurable_const.piecewise (boundaryClosed C c R f).measurableSet ih

end
end XuGap.ActualRepairReferenceMeasurable851
#print axioms XuGap.ActualRepairReferenceMeasurable851.fitClosed
#print axioms XuGap.ActualRepairReferenceMeasurable851.passesClosed
#print axioms XuGap.ActualRepairReferenceMeasurable851.firstFitMeasurable

namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualRepairReferenceCell851
  XuGap.ActualRepairReferenceSchedule851 XuGap.ActualRepairReferenceGenerated851
  XuGap.ActualRepairReferenceMeasurable851 MeasureTheory
noncomputable section
variable {n:ℕ}[NeZero n]{Cell Z:Type}[MeasurableSpace Z]
variable (C:CellComplex (n:=n) (Cell:=Cell))
theorem actualOldNativeRepairReferenceMeasurable432
    (U:Z→Config n)(g:Z→Frames n Cell)(hU:Measurable U)(hg:Measurable g)(a:ℝ):
    Measurable (fun z=>repairedReference C (U z) a (g z)):=by
  classical
  apply measurable_pi_lambda
  intro e
  let S:Set Z:={z|passes C (U z) (C.owns e) a}
  have hS:MeasurableSet S:=(passesClosed C (C.owns e) a).measurableSet.preimage hU
  change Measurable (fun z=>if passes C (U z) (C.owns e) a then U z e else
    (g z (C.owns e) e.1)⁻¹*g z (C.owns e) (advance e.1 e.2))
  have h:= (measurable_pi_apply (C.owns e)).comp hg
  exact ((measurable_pi_apply e).comp hU).piecewise hS
    (((measurable_pi_apply e.1).comp h).inv.mul ((measurable_pi_apply (advance e.1 e.2)).comp h))

theorem actualOldNativeRepairScheduleFramesMeasurable432(a:ℝ)(R:ℕ→ℝ)(rank:Cell→ℕ)
    (net:Cell→List (Site n→SU2))(K:ℕ):
    Measurable (fun U:Config n=>scheduleFrames C U a R rank net K):=by
  induction K with
  | zero=>exact measurable_const
  | succ k ih=>
    apply measurable_pi_lambda
    intro c
    by_cases h:rank c=k
    · change Measurable (fun U:Config n=> if rank c=k then
        firstFit C (repairedReference C U a (scheduleFrames C U a R rank net k)) c (R k) (net c)
        else scheduleFrames C U a R rank net k c)
      simp only [if_pos h]
      exact (firstFitMeasurable C c (R k) (net c)).comp
        (actualOldNativeRepairReferenceMeasurable432 C id _ measurable_id ih a)
    · change Measurable (fun U:Config n=> if rank c=k then
        firstFit C (repairedReference C U a (scheduleFrames C U a R rank net k)) c (R k) (net c)
        else scheduleFrames C U a R rank net k c)
      simp only [if_neg h]
      exact (measurable_pi_apply c).comp ih
theorem actualOldNativeGeneratedReferenceMeasurable432(a:ℝ)(R:ℕ→ℝ)(rank:Cell→ℕ)
    (net:Cell→List (Site n→SU2))(K:ℕ):
    Measurable (fun U:Config n=>generatedReference C U a R rank net K):=
  actualOldNativeRepairReferenceMeasurable432 C id _ measurable_id
    (actualOldNativeRepairScheduleFramesMeasurable432 C a R rank net K) a
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeGeneratedReferenceMeasurable432

namespace XuGap.ActualReplicaPlaquette851
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualReplicaParent851
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]
def centeredReplica (L:ℕ)(U:Config m):Config n:=
  fun e=>if crosses L e.1 e.2 then U (physicalParent L e.1,e.2) else 1
end
end XuGap.ActualReplicaPlaquette851
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualReplicaParent851 XuGap.ActualReplicaPlaquette851
  XuGap.ActualRepairReferenceCell851 XuGap.ActualRepairReferenceSchedule851
  XuGap.ActualRepairReferenceGenerated851 XuGap.ActualRepairedGaugeFrame851
  XuGap.ActualRepairClippedField851 MeasureTheory
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]{Cell Z:Type}[MeasurableSpace Z]
theorem actualOldNativeInverseFrameMeasurable432(g:Z→Site n→SU2)(hg:Measurable g):
    Measurable (fun z x=>(g z x)⁻¹):=by
  apply measurable_pi_lambda
  intro x
  exact ((measurable_pi_apply x).comp hg).inv
theorem actualOldNativeUndoPathFamilyMeasurable432(U:Z→Config n)(hU:Measurable U)
    (root:Site n→Site n)(route:Site n→List Step):
    Measurable (fun z x=>(signedTransport (U z) (root x) (route x))⁻¹):=by
  apply measurable_pi_lambda
  intro x
  exact ((actualOldNativeSignedTransportMeasurable432 (root x) (route x)).comp hU).inv
theorem actualOldNativeCenteredReplicaMeasurable432(L:ℕ)(U:Z→Config m)(hU:Measurable U):
    Measurable (fun z=>(centeredReplica L (U z):Config n)):=by
  apply measurable_pi_lambda
  intro e
  by_cases h:crosses L e.1 e.2
  · simp only [centeredReplica,if_pos h]
    exact (measurable_pi_apply (physicalParent L e.1,e.2)).comp hU
  · simp only [centeredReplica,if_neg h]
    exact measurable_const

theorem actualOldNativeFramedGeneratedReferenceMeasurable432
    (C:CellComplex (n:=n) (Cell:=Cell))(f:Site n→SU2)
    (U:Z→Config n)(hU:Measurable U)(a:ℝ)(R:ℕ→ℝ)(rank:Cell→ℕ)
    (net:Cell→List (Site n→SU2))(K:ℕ):
    Measurable (fun z=>gaugeFrame f (generatedReference C (gaugeFrame (fun x=>(f x)⁻¹) (U z)) a R rank net K)):=
  actualOldNativeGaugeFrameMeasurable432 _ _ measurable_const
    ((actualOldNativeGeneratedReferenceMeasurable432 C a R rank net K).comp
      (actualOldNativeGaugeFrameMeasurable432 _ _ measurable_const hU))

theorem actualOldNativeAlignedFineReadMeasurable432
    (L:ℕ)(U:Z→Config m)(V Vs:Z→Config n)
    (hU:Measurable U)(hV:Measurable V)(hVs:Measurable Vs)
    (root:Site n→Site n)(route:Site n→List Step)(d0:ℝ)(χ:ℝ→ℝ)(hχ:Measurable χ):
    Measurable (fun z=>gaugeFrame (fun x=>(signedTransport (V z) (root x) (route x))⁻¹)
      (clippedField (gaugeFrame (fun x=>((signedTransport (Vs z) (root x) (route x))⁻¹)⁻¹) (Vs z))
        (centeredReplica L (U z)) d0 χ)):=by
  exact actualOldNativeGaugeFrameMeasurable432 _ _
    (actualOldNativeUndoPathFamilyMeasurable432 V hV root route)
    (actualOldNativeClippedFieldMeasurable432 _ _
      (actualOldNativeGaugeFrameMeasurable432 _ _
        (actualOldNativeInverseFrameMeasurable432 _ (actualOldNativeUndoPathFamilyMeasurable432 Vs hVs root route)) hVs)
      (actualOldNativeCenteredReplicaMeasurable432 L U hU) d0 χ hχ)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeFramedGeneratedReferenceMeasurable432
#print axioms Step17Source.Occupied.Marked.actualOldNativeAlignedFineReadMeasurable432

namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualReplicaParent851 XuGap.ActualReplicaPlaquette851
  XuGap.ActualRepairReferenceCell851 XuGap.ActualRepairReferenceGenerated851
  XuGap.ActualRepairedGaugeFrame851 XuGap.ActualRepairClippedField851 MeasureTheory
noncomputable section
set_option maxHeartbeats 1200000
variable {n m:ℕ}[NeZero n][NeZero m]{FineCell CoarseCell:Type}
theorem actualOldNativeHeldScheduledPhysicalRolesBorel432
    (L:ℕ)(U:Config m)(gf:Site n→SU2)(gc:Site m→SU2)
    (CF:CellComplex (n:=n) (Cell:=FineCell))(CC:CellComplex (n:=m) (Cell:=CoarseCell))
    (aF aC:ℝ)(RF RC:ℕ→ℝ)(rankF:FineCell→ℕ)(rankC:CoarseCell→ℕ)
    (netF:FineCell→List (Site n→SU2))(netC:CoarseCell→List (Site m→SU2))(KF KC:ℕ)
    (d0:ℝ)(χ:ℝ→ℝ)(hχ:Measurable χ)(root:Site n→Site n)(route:Site n→List Step):
    let Vs:=fun V:Config n=>gaugeFrame gf (generatedReference CF (gaugeFrame (fun x=>(gf x)⁻¹) V) aF RF rankF netF KF)
    let Us:=gaugeFrame gc (generatedReference CC (gaugeFrame (fun x=>(gc x)⁻¹) U) aC RC rankC netC KC)
    let undo:=fun V:Config n=>fun x=>(signedTransport V (root x) (route x))⁻¹
    let Vf:=fun V:Config n=>gaugeFrame (undo V)
      (clippedField (gaugeFrame (fun x=>(undo (Vs V) x)⁻¹) (Vs V)) (centeredReplica L Us) d0 χ)
    let Vcolumn:=fun V:Config n=>gaugeFrame (undo V)
      (clippedField (gaugeFrame (fun x=>(undo V x)⁻¹) V) (centeredReplica L Us) d0 χ)
    Measurable Vs ∧ Measurable (fun _:Config n=>Us) ∧ Measurable Vf ∧ Measurable Vcolumn:=by
  intro Vs Us undo Vf Vcolumn
  have hVs:Measurable Vs:=actualOldNativeFramedGeneratedReferenceMeasurable432 CF gf id measurable_id aF RF rankF netF KF
  have hUs:Measurable (fun _:Config n=>Us):=measurable_const
  exact ⟨hVs,hUs,
    actualOldNativeAlignedFineReadMeasurable432 L (fun _=>Us) id Vs hUs measurable_id hVs root route d0 χ hχ,
    actualOldNativeAlignedFineReadMeasurable432 L (fun _=>Us) id id hUs measurable_id measurable_id root route d0 χ hχ⟩
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeHeldScheduledPhysicalRolesBorel432


namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeGroupedPathPrice851 XuGap.ActualRepairReferenceCell851
  XuGap.ActualReplicaParent851 XuGap.ActualReplicaPlaquette851
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]
structure ActualAuxiliaryForestPaths (n:ℕ) [NeZero n] where
  root:Site n→Site n
  route:Site n→List Step
  endpoint:∀x,endSigned (root x) (route x)=x
  rootPath : ∀ x, root x = x → route x = []
  bound:ℕ
  length_bound:∀x,(route x).length≤bound

end
end Step17Source.Occupied.Marked
/-! Literal ordinary old one-grid auxiliary forest, directly on
the original centered native parent coordinates. No hard16
expansion and no substitute siteEquiv. The per-block axis order
is the actual chosen ordinary tag. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualReplicaParent851 XuGap.ActualReplicaPlaquette851
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualNativePathEdit948
noncomputable section
open scoped BigOperators
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
variable {n m:ℕ}[NeZero n][NeZero m]

def actualOldNativeCoord432(x:Site n)(j:Fin 4):ZMod n:=((coord x j).val:ZMod n)

theorem actualOldNativeCoordAdvance432(x:Site n)(i j:Fin 4):
    actualOldNativeCoord432 (advance x i) j=
      actualOldNativeCoord432 x j+if i=j then 1 else 0:=by
  unfold actualOldNativeCoord432
  rw [coordAdvance]
  by_cases h:i=j
  · subst j
    simp [Fin.val_add,ZMod.natCast_mod]
  · simp [h]

theorem actualOldNativeCoordRetreat432(x:Site n)(i j:Fin 4):
    actualOldNativeCoord432 (retreat x i) j=
      actualOldNativeCoord432 x j-(if i=j then 1 else 0):=by
  have h:=actualOldNativeCoordAdvance432 (retreat x i) i j
  rw [advance_retreat] at h
  exact eq_sub_of_add_eq h.symm

theorem actualOldNativeCoordEndSigned432(x:Site n)(p:List Step)(j:Fin 4):
    actualOldNativeCoord432 (endSigned x p) j=
      actualOldNativeCoord432 x j+(signedNet p j:ZMod n):=by
  induction p generalizing x with
  | nil => simp [endSigned,signedNet]
  | cons s p ih =>
    change actualOldNativeCoord432 (endSigned (stepEnd x s) p) j=_
    rw [ih]
    cases s with
    | inl i =>
      rw [show stepEnd x (.inl i)=advance x i from rfl,actualOldNativeCoordAdvance432]
      by_cases h:i=j <;> simp [signedNet,h] <;> ring
    | inr i =>
      rw [show stepEnd x (.inr i)=retreat x i from rfl,actualOldNativeCoordRetreat432]
      by_cases h:i=j <;> simp [signedNet,h] <;> ring

def actualOldNativeCenteredOffset432(L:ℕ)(x:Site n):LiftVector:=
  fun j=>(((coord x j).val+(L-1)/2)%L:ℕ)-(((L-1)/2:ℕ):ℤ)

def actualOldNativeCenteredRoot432(L:ℕ)(hL:0<L)(hn:n=L*m)(x:Site n):Site n:=
  fineCenter L hL hn (physicalParent L x)

theorem actualOldNativeParentCoord432(L:ℕ)(x:Site n)(j:Fin 4):
    (coord (physicalParent (m:=m) L x) j).val=
      (((coord x j).val+(L-1)/2)/L)%m:=by
  have h:=fromNativeSiteCoord (nativeCenteredParent (m:=m) L x) j
  have hh:=congrArg ZMod.val h
  have hlt := (coord (fromNativeSite (nativeCenteredParent (m:=m) L x)) j).isLt
  have hh' : (coord (fromNativeSite (nativeCenteredParent (m:=m) L x)) j).val % m =
      (((coord x j).val+(L-1)/2)/L)%m := by
    simpa [nativeCenteredParent,ZMod.val_natCast] using hh
  rw [Nat.mod_eq_of_lt hlt] at hh'
  exact hh'

/-- Exact modular identity of genuine native old centered parent
and offset; includes the wrap without changing the physical root. -/
theorem actualOldNativeRootOffset432
    (L:ℕ)(hL:0<L)(hn:n=L*m)(x:Site n)(j:Fin 4):
    actualOldNativeCoord432 (actualOldNativeCenteredRoot432 L hL hn x) j+
      (actualOldNativeCenteredOffset432 L x j:ZMod n)=actualOldNativeCoord432 x j:=by
  unfold actualOldNativeCoord432 actualOldNativeCenteredRoot432 actualOldNativeCenteredOffset432
  rw [fineCenterCoord,actualOldNativeParentCoord432]
  let a:ℕ:=(coord x j).val
  let c:ℕ:=(L-1)/2
  let q:ℕ:=(a+c)/L
  let r:ℕ:=(a+c)%L
  change ((L*(q%m):ℕ):ZMod n)+(((r:ℤ)-(c:ℤ):ℤ):ZMod n)=(a:ZMod n)
  have hqm:=Nat.mod_add_div q m
  have hqr:=Nat.mod_add_div (a+c) L
  have hqcast:=congrArg (fun v:ℕ=>(v:ZMod n)) hqm
  have hrcast:=congrArg (fun v:ℕ=>(v:ZMod n)) hqr
  push_cast at hqcast hrcast ⊢
  have hz:(L:ZMod n)*(m:ZMod n)=0:=by
    rw [←Nat.cast_mul,←hn]
    exact ZMod.natCast_self _
  have hv:(L:ZMod n)*((q%m:ℕ):ZMod n)=(L:ZMod n)*(q:ZMod n):=by
    calc
      _=(L:ZMod n)*(((q%m:ℕ):ZMod n)+(m:ZMod n)*((q/m:ℕ):ZMod n)):=by
        rw [mul_add,←mul_assoc,hz,zero_mul,add_zero]
      _=_:=by rw [hqcast]
  rw [hv]
  rw [←add_sub_assoc]
  linear_combination hrcast

/-- One actual native block axis order per physical parent. -/
def actualOldNativeTreeRoute432(L:ℕ)(tag:Site m→FrameOrder)(x:Site n):List Step:=
  actualOrderedLiftRoute (tag (physicalParent L x)) (actualOldNativeCenteredOffset432 L x)

theorem actualOldNativeTreeRouteEnd432
    (L:ℕ)(hL:0<L)(hn:n=L*m)(tag:Site m→FrameOrder)(x:Site n):
    endSigned (actualOldNativeCenteredRoot432 L hL hn x) (actualOldNativeTreeRoute432 L tag x)=x:=by
  apply siteCoordInjective
  intro j
  change actualOldNativeCoord432 (endSigned _ _) j=actualOldNativeCoord432 x j
  rw [actualOldNativeCoordEndSigned432,actualOldNativeTreeRoute432,actualOrderedLiftNet]
  exact actualOldNativeRootOffset432 L hL hn x j

theorem actualOldNativeOffsetBound432(L:ℕ)(hL:0<L)(x:Site n)(j:Fin 4):
    (actualOldNativeCenteredOffset432 L x j).natAbs≤L-1:=by
  unfold actualOldNativeCenteredOffset432
  have h:=Nat.mod_lt ((coord x j).val+(L-1)/2) hL
  omega

theorem actualOldNativeTreeRouteLen432
    (L:ℕ)(hL:0<L)(tag:Site m→FrameOrder)(x:Site n):
    (actualOldNativeTreeRoute432 L tag x).length≤4*(L-1):=by
  unfold actualOldNativeTreeRoute432 actualOrderedLiftRoute
  simp only [List.length_append]
  have h(j:Fin 4):
      (axisRoute j (actualOldNativeCenteredOffset432 L x j)).length≤L-1:=by
    unfold axisRoute
    split <;> simp [actualOldNativeOffsetBound432 L hL x j]
  have h0:=h (tag (physicalParent L x) 0)
  have h1:=h (tag (physicalParent L x) 1)
  have h2:=h (tag (physicalParent L x) 2)
  have h3:=h (tag (physicalParent L x) 3)
  omega

theorem actualOldNativeRootFineCenter432
    (L:ℕ)(hL:0<L)(hn:n=L*m)(y:Site m):
    actualOldNativeCenteredRoot432 L hL hn (fineCenter L hL hn y)=fineCenter L hL hn y:=by
  unfold actualOldNativeCenteredRoot432
  rw [fineCenterParent]

theorem actualOldNativeRouteAtFineCenter432
    (L:ℕ)(hL:0<L)(hn:n=L*m)(tag:Site m→FrameOrder)(y:Site m):
    actualOldNativeTreeRoute432 L tag (fineCenter L hL hn y)=[]:=by
  have hc:(L-1)/2<L:=by omega
  have hz:actualOldNativeCenteredOffset432 L (fineCenter L hL hn y)=(fun _=>0):=by
    funext j
    unfold actualOldNativeCenteredOffset432
    rw [fineCenterCoord]
    simp [Nat.mod_eq_of_lt hc]
  simp [actualOldNativeTreeRoute432,hz,actualOrderedLiftRoute,axisRoute]


end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeTreeRouteEnd432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRouteAtFineCenter432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualRepairCompatiblePair851
  XuGap.ActualReplicaPlaquette851
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]

def actualOldNativeAuxiliaryForest432
    (L:ℕ)(hL:0<L)(hn:n=L*m)(tag:Site m→FrameOrder):ActualAuxiliaryForestPaths n where
  root:=actualOldNativeCenteredRoot432 L hL hn
  route:=actualOldNativeTreeRoute432 L tag
  endpoint:=actualOldNativeTreeRouteEnd432 L hL hn tag
  rootPath:=by
    intro x hx
    rw [←hx]
    unfold actualOldNativeCenteredRoot432
    exact actualOldNativeRouteAtFineCenter432 L hL hn tag (physicalParent L x)
  bound:=4*(L-1)
  length_bound:=actualOldNativeTreeRouteLen432 L hL tag

theorem actualOldNativeAuxiliaryForestRoots432
    (L:ℕ)(hL:0<L)(hn:n=L*m)(tag:Site m→FrameOrder)(y:Site m):
    (actualOldNativeAuxiliaryForest432 L hL hn tag).root (fineCenter L hL hn y)=fineCenter L hL hn y:=
  actualOldNativeRootFineCenter432 L hL hn y

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeAuxiliaryForestRoots432
namespace XuGap.ActualRepairCompatiblePair851
open ActualFiniteSU2OverlapU01 XuGap.ActualRepairedGaugeFrame851
  XuGap.ActualRepairClippedField851 XuGap.ActualReplicaPlaquette851
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]
def repairedFine (L:ℕ)(Ustar:Config m)(V:Config n)(g:Site n→SU2)
    (d0:ℝ)(χ:ℝ→ℝ):Config n:=
  gaugeFrame g (clippedField (gaugeFrame (fun x=>(g x)⁻¹) V) (centeredReplica L Ustar) d0 χ)
end
end XuGap.ActualRepairCompatiblePair851
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualRepairReferenceCell851
  XuGap.ActualRepairReferenceGenerated851 XuGap.ActualRepairCompatiblePair851 XuGap.ActualRepairedGaugeFrame851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeSignedPathStokes948
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]{Cell:Type}
abbrev ActualOldNativeAuxiliaryForestPaths432(n:ℕ)[NeZero n]:=ActualAuxiliaryForestPaths n
def actualOldNativeHeldAuxForest432(L:ℕ)(hL:0<L)(hn:n=L*m)(tag:Site m→FrameOrder):ActualOldNativeAuxiliaryForestPaths432 n:=
  actualOldNativeAuxiliaryForest432 L hL hn tag
def actualOldNativeAuxiliaryUndoFrame432(U:Config n)(F:ActualOldNativeAuxiliaryForestPaths432 n)(x:Site n):SU2:=
  (signedTransport U (F.root x) (F.route x))⁻¹
def actualOldNativeScheduledReference432(U:Config n)(f:Site n→SU2)
    (C:CellComplex (n:=n) (Cell:=Cell))(a:ℝ)(R:ℕ→ℝ)(rank:Cell→ℕ)
    (net:Cell→List (Site n→SU2))(K:ℕ):Config n:=
  gaugeFrame f (generatedReference C (gaugeFrame (fun x=>(f x)⁻¹) U) a R rank net K)
end
end Step17Source.Occupied.Marked
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualRepairReferenceCell851
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualRepairedGaugeFrame851
  XuGap.ActualRepairClippedField851 XuGap.ActualReplicaPlaquette851
noncomputable section
set_option quotPrecheck false
variable {n m:ℕ}[NeZero n][NeZero m]

def actualOldNativeAlignedCompatibleFine432 (L:ℕ)(Ustar:Config m)(V Vs:Config n)
    (F:ActualOldNativeAuxiliaryForestPaths432 n)(d0:ℝ)(χ:ℝ→ℝ):Config n:=
  gaugeFrame (actualOldNativeAuxiliaryUndoFrame432 V F)
    (clippedField (gaugeFrame (fun x=>(actualOldNativeAuxiliaryUndoFrame432 Vs F x)⁻¹) Vs)
      (centeredReplica L Ustar) d0 χ)

def actualOldNativeHeldAlignedScheduledCore432 {FineCell CoarseCell:Type}
    (L:ℕ)(V:Config n)(U:Config m)(gf:Site n→SU2)(gc:Site m→SU2)
    (CF:XuGap.ActualRepairReferenceCell851.CellComplex (n := n) (Cell := FineCell))
    (CC:XuGap.ActualRepairReferenceCell851.CellComplex (n := m) (Cell := CoarseCell))
    (aF aC:ℝ)(RF RC:ℕ→ℝ)(rankF:FineCell→ℕ)(rankC:CoarseCell→ℕ)
    (netF:FineCell→List (Site n→SU2))(netC:CoarseCell→List (Site m→SU2))(KF KC:ℕ)
    (d0:ℝ)(χ:ℝ→ℝ)(F:ActualOldNativeAuxiliaryForestPaths432 n):ActualOldNativeHeldPair432 n m:=
  let Vs:=actualOldNativeScheduledReference432 V gf CF aF RF rankF netF KF
  let Us:=actualOldNativeScheduledReference432 U gc CC aC RC rankC netC KC
  ⟨Vs,Us,actualOldNativeAlignedCompatibleFine432 L Us V Vs F d0 χ,
    repairedFine L Us V (actualOldNativeAuxiliaryUndoFrame432 V F) d0 χ⟩


end
end Step17Source.Occupied.Marked
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualRepairReferenceCell851
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2000000

/-- Fixed actual original repair instruction roster for ONE physical
raw field variable and one held coarse configuration. The auxiliary
forest is reconstructed from the original literal tag, and both
reference fits from the actual ordered finite-net schedule. -/
structure ActualOldNativeAlignedScheduledRepair432 (n m:ℕ)[NeZero n][NeZero m]
    (FineCell CoarseCell:Type) where
  L:ℕ
  hL:0<L
  hNM:n=L*m
  V:Config m
  gf:Site n→SU2
  gc:Site m→SU2
  CF:XuGap.ActualRepairReferenceCell851.CellComplex (n := n) (Cell := FineCell)
  CC:XuGap.ActualRepairReferenceCell851.CellComplex (n := m) (Cell := CoarseCell)
  aF:ℝ
  aC:ℝ
  RF:ℕ→ℝ
  RC:ℕ→ℝ
  rankF:FineCell→ℕ
  rankC:CoarseCell→ℕ
  netF:FineCell→List (Site n→SU2)
  netC:CoarseCell→List (Site m→SU2)
  KF:ℕ
  KC:ℕ
  tag:Site m→FrameOrder
  d0:ℝ
  χ:ℝ→ℝ

namespace ActualOldNativeAlignedScheduledRepair432
variable {n m:ℕ}[NeZero n][NeZero m]{FineCell CoarseCell:Type}
variable (R:ActualOldNativeAlignedScheduledRepair432 n m FineCell CoarseCell)

def pair (U:Config n):ActualOldNativeHeldPair432 n m:=
  actualOldNativeHeldAlignedScheduledCore432 R.L U R.V R.gf R.gc R.CF R.CC R.aF R.aC R.RF R.RC
    R.rankF R.rankC R.netF R.netC R.KF R.KC R.d0 R.χ
    (actualOldNativeHeldAuxForest432 R.L R.hL R.hNM R.tag)


end ActualOldNativeAlignedScheduledRepair432
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.ActualOldNativeAlignedScheduledRepair432.pair
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualRepairReferenceCell851 MeasureTheory
noncomputable section
set_option maxHeartbeats 2200000
namespace ActualOldNativeAlignedScheduledRepair432
variable {n m:ℕ}[NeZero n][NeZero m]{FineCell CoarseCell:Type}
variable (R:ActualOldNativeAlignedScheduledRepair432 n m FineCell CoarseCell)
theorem pairRolesMeasurable (hχ:Measurable R.χ):
    Measurable (fun U=>(R.pair U).Vstar) ∧ Measurable (fun U=>(R.pair U).Ustar) ∧
      Measurable (fun U=>(R.pair U).Vf) ∧ Measurable (fun U=>(R.pair U).Vcolumn):=
  actualOldNativeHeldScheduledPhysicalRolesBorel432 R.L R.V R.gf R.gc R.CF R.CC R.aF R.aC R.RF R.RC
    R.rankF R.rankC R.netF R.netC R.KF R.KC R.d0 R.χ hχ
    (actualOldNativeHeldAuxForest432 R.L R.hL R.hNM R.tag).root
    (actualOldNativeHeldAuxForest432 R.L R.hL R.hNM R.tag).route
end ActualOldNativeAlignedScheduledRepair432
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.ActualOldNativeAlignedScheduledRepair432.pairRolesMeasurable

