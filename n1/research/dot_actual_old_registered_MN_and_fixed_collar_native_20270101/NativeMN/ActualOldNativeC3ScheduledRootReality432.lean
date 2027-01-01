import ActualOldNativeC3RealReverse432
import ActualOldNativeC3ScheduledContourSafe432

/-! Actual scheduled root ordinary real reversal on the physical Fourier
fundamental cube, with the actual determinant-safe same circle. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped Matrix BigOperators Matrix.Norms.Elementwise
open Set MeasureTheory

theorem actualOldNativeC3ScheduledRootReality432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)
    (hOdd:step.L%2=1)(hL:3≤step.L)(hK:4≤step.J)(hJK:step.J≤J)(hKJ:J≤step.J+1)
    (κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(hκs:κmin≤step.κ)
    (D:ℝ)(hD:0≤D)
    (hDen:∀ε:ℤ,ε=1 ∨ ε= -1→∀a:Fin 4,∀p:HistMomentum,‖p‖≤6→
      ‖(((ε:ℂ)*Complex.I*(∫t in (0:ℝ)..1,Complex.exp ((ε:ℂ)*Complex.I*(t:ℂ)*p a))))⁻¹‖≤D)
    (hBlock:actualOldNativeC3BlockSquareThreshold432 J κmin D≤(step.L:ℝ)^2)
    (p:HistMomentum)(hp:∀i,(p i).im=0∧|(p i).re|≤Real.pi):
    let S:=actualOldDiagonalHistory432 steps
    let row:=actualOldNativeC3CompleteScheduledRow432 J step.J κmin D
    actualOrdinaryC3root S step row (-p)=(actualOrdinaryC3root S step row p).map star:=by
  let S:=actualOldDiagonalHistory432 steps
  let row:=actualOldNativeC3CompleteScheduledRow432 J step.J κmin D
  let F:=actualOrdinaryFstar S step row
  let B:=actualOrdinaryC3 S step row
  let C:=row.complementRoot
  let v:=actualOldNativeC3ContourWidth432 J step.J κmin D
  have hSpec:=actualOldNativeC3ScheduledPositive432 J steps step hA hJ hOdd hL hK hJK hKJ
    κmin hmin hκ hκs D hD hDen hBlock p hp
  have hm:0<C.lower:=hSpec.1
  let I:HistThree:=⟨{0,1,2},by decide⟩
  have hmM:C.lower≤C.upper:=(hSpec.2.1 I).trans (hSpec.2.2.1 I)
  have hSafe:=actualOldNativeC3ScheduledContourSafe432 J steps step hA hJ hOdd hL hK hJK hKJ
    κmin hmin hκ hκs D hD hDen hBlock
  have hv:0<v:=hSafe.1
  have hpv:p∈actualHistoryComplexBox432 v:=by
    intro i;exact ⟨(hp i).2.trans_lt (by linarith),by simp [(hp i).1,hv]⟩
  change actualPositiveContourRoot C.lower C.upper B (-p)=(actualPositiveContourRoot C.lower C.upper B p).map star
  apply actualPositiveContourRootConj432 C.lower C.upper B B p (-p) hm hmM
    (actualOldNativeC3RealReverse432 F row.γ3 p (fun i=>(hp i).1))
  intro t
  rw [Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero]
  intro he
  have h:((C.lower/2)^(Fintype.card HistThree))/2≤
      ‖(actualOldNativeRootContourMatrix432 B C.lower C.upper p t).det‖:=(hSafe.2.2 p hpv t).1
  change (actualOldNativeRootContourMatrix432 B C.lower C.upper p t).det=0 at he
  rw [he,norm_zero] at h
  exact (not_le_of_gt (by positivity:0<((C.lower/2)^(Fintype.card HistThree))/2)) h

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeC3ScheduledRootReality432
