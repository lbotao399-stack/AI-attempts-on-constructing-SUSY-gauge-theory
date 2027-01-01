import ActualOldNativeC3ScheduledContourSafe432
import ActualOldNativePositiveRootDifferentiableOn432
import ActualOldNativePositiveRootEntryBound432
import ActualOldNativeC3FromDefectRealAnalytic432

/-! Actual C3root is the original prescribed contour integral on
the literal positive scheduled row. Its common analytic strip,
entry cap and periodic seam are uniform before the current L. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped Matrix BigOperators Matrix.Norms.Elementwise
open Set MeasureTheory

def actualOldNativeC3RootEntryCap432(J K:ℕ)(κmin D:ℝ):ℝ:=
  let C:=actualOldNativeC3ScheduledRootBounds432 J K κmin D
  Real.sqrt (C.lower+C.upper+1)*actualOldNativeC3ContourInverseCap432 J K κmin D*(C.upper/2)

theorem actualOldNativeC3ScheduledRootCell432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)
    (hOdd:step.L%2=1)(hL:3≤step.L)(hK:4≤step.J)(hJK:step.J≤J)(hKJ:J≤step.J+1)
    (κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(hκs:κmin≤step.κ)
    (D:ℝ)(hD:0≤D)
    (hDen:∀ε:ℤ,ε=1 ∨ ε= -1→∀a:Fin 4,∀p:HistMomentum,‖p‖≤6→
      ‖(((ε:ℂ)*Complex.I*(∫t in (0:ℝ)..1,Complex.exp ((ε:ℂ)*Complex.I*(t:ℂ)*p a))))⁻¹‖≤D)
    (hBlock:actualOldNativeC3BlockSquareThreshold432 J κmin D≤(step.L:ℝ)^2):

    let S:=actualOldDiagonalHistory432 steps
    let row:=actualOldNativeC3CompleteScheduledRow432 J step.J κmin D
    let v:=actualOldNativeC3ContourWidth432 J step.J κmin D
    0<v∧
    (∀p∈actualHistoryComplexBox432 v,∀i j,DifferentiableAt ℂ (fun q=>actualOrdinaryC3root S step row q i j) p)∧
    (∀p∈actualHistoryComplexBox432 v,∀i j,‖actualOrdinaryC3root S step row p i j‖≤actualOldNativeC3RootEntryCap432 J step.J κmin D)∧
    ActualOldNativeMatrixSeam432 (actualOrdinaryC3root S step row) v:=by
  let K:=step.J
  let σ:=actualOldNativeC3StageSigma432 J κmin D
  let σ':=actualOldNativeC3StageSigma432 K κmin D
  let S:=actualOldDiagonalHistory432 steps
  let row:=actualOldNativeC3CompleteScheduledRow432 J K κmin D
  let C:=row.complementRoot
  let F:=actualOrdinaryFstar S step row
  let B:=actualOrdinaryC3 S step row
  let γ:=actualOldNativeC3ScheduledGamma432 J K κmin D
  let w:=actualOldNativeScheduledC3ComplexWidth432 J K κmin D
  let W:=actualOldNativeFstarUniformWidth432 J K κmin σ σ'
  let v:=actualOldNativeC3ContourWidth432 J K κmin D
  let Q:=actualOldNativeC3ContourInverseCap432 J K κmin D
  have hσ:0≤σ:=(actualOldNativeC3StageSigmaPositive432 J κmin D).le
  have hσ':0≤σ':=(actualOldNativeC3StageSigmaPositive432 K κmin D).le
  have hSpec:=actualOldNativeC3ScheduledPositive432 J steps step hA hJ hOdd hL hK hJK hKJ
    κmin hmin hκ hκs D hD hDen hBlock
  have h0:∀i,((0:HistMomentum) i).im=0∧|((0:HistMomentum) i).re|≤Real.pi:=by
    intro i;simp [Real.pi_pos.le]
  have hm:0<C.lower:=(hSpec 0 h0).1
  let I:HistThree:=⟨{0,1,2},by decide⟩
  have hmM:C.lower≤C.upper:=((hSpec 0 h0).2.1 I).trans ((hSpec 0 h0).2.2.1 I)
  have hSafe:=actualOldNativeC3ScheduledContourSafe432 J steps step hA hJ hOdd hL hK hJK hKJ
    κmin hmin hκ hκs D hD hDen hBlock
  have hv:0<v:=hSafe.1
  have hvw:v≤w/2:=hSafe.2.1
  have hCell:=actualOldNativeC3UniformCell432 J steps step hA hJ hOdd hL hK hJK hKJ
    κmin σ σ' γ hmin hκ hκs hσ hσ' C
  have hw:0<w:=actualOldNativeDoubleLiftWidthPositive432 W hCell.1
  have hWW:w≤W:=actualOldNativeDoubleLiftWidthLe432 W hCell.1
  have hvW:v≤W:=by linarith
  have hB:=actualOldNativeFstarUniformDoubleBianchi432 J steps step hA hJ hOdd hL hK hJK hKJ
    κmin σ σ' γ hmin hκ hκs hσ hσ' C
  have hRA:∀p∈actualHistoryComplexBox432 v,∀i j,AnalyticAt ℝ (fun q=>B q i j) p:=
    fun p hp i j=>actualOldNativeC3FromDefectRealAnalytic432 F γ W hB.2.2.2.1
      p (actualOldNativeThinBoxMono432 _ _ hvW p hp) i j
  have hDiff:∀p∈actualHistoryComplexBox432 v,∀i j,DifferentiableAt ℂ (fun q=>B q i j) p:=
    fun p hp i j=>hCell.2.1 p (actualOldNativeThinBoxMono432 _ _ hvW p hp) i j
  have hSeam:ActualOldNativeMatrixSeam432 B v:=fun p i hp hq=>
    hCell.2.2 p i (actualOldNativeThinBoxMono432 _ _ hvW p hp) (actualOldNativeThinBoxMono432 _ _ hvW _ hq)
  have hNZ:∀p∈actualHistoryComplexBox432 v,∀t∈Set.Icc (0:ℝ) 1,
      (actualOldNativeRootContourMatrix432 B C.lower C.upper p t).det≠0:=by
    intro p hp t ht he
    have h:= (hSafe.2.2 p hp t).1
    rw [he,norm_zero] at h
    have hh:0<((C.lower/2)^(Fintype.card HistThree))/2:=by positivity
    exact (not_le_of_gt hh) h
  have h0v:(0:HistMomentum)∈actualHistoryComplexBox432 v:=by intro i;simp;exact ⟨by positivity,hv⟩
  have hQ:0≤Q:=(norm_nonneg _).trans ((hSafe.2.2 0 h0v 0).2 I I)
  have hD':∀i j,DifferentiableOn ℂ (fun q=>actualOrdinaryC3root S step row q i j) (actualHistoryComplexBox432 v):=
    fun i j=>actualOldNativePositiveRootDifferentiableOn432 B C.lower C.upper v hm hmM hRA hDiff hNZ i j
  exact ⟨hv,fun p hp i j=>(hD' i j p hp).differentiableAt ((actualHistoryComplexBoxIsOpen432 v).mem_nhds hp),
    fun p hp i j=>actualOldNativePositiveRootEntryBound432 B C.lower C.upper Q hm hmM hQ p
      (fun t _ a b=>(hSafe.2.2 p hp t).2 a b) i j,
    actualOldNativePositiveRootSeam432 B C.lower C.upper v hSeam⟩

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeC3ScheduledRootCell432
