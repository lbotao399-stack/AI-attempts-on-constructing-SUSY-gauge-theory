import ActualOldNativeRootContourUniformSafe432
import ActualOldNativeUniformC3ComplexCap432
import ActualOldNativeC3ScheduledPositive432

/-! Actual native scheduled C3 root circle: no independent spectral
interval, contour inverse or complex cap is supplied. The interval
and all comparison constants are from the same before-L old row. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped Matrix BigOperators Matrix.Norms.Elementwise
open Set MeasureTheory

def actualOldNativeScheduledC3ComplexWidth432(J K:ℕ)(κmin D:ℝ):ℝ:=
  actualOldNativeCpreWidth432 J K κmin (actualOldNativeC3StageSigma432 J κmin D)
    (actualOldNativeC3StageSigma432 K κmin D)

def actualOldNativeScheduledC3ComplexCap432(J K:ℕ)(κmin D:ℝ):ℝ:=
  actualOldNativeC3ScheduledCpreCap432 J K κmin D+
  |actualOldNativeC3ScheduledGamma432 J K κmin D| * (4*(Real.exp (actualOldNativeScheduledC3ComplexWidth432 J K κmin D)+1))^2

def actualOldNativeC3ContourWidth432(J K:ℕ)(κmin D:ℝ):ℝ:=
  let C:=actualOldNativeC3ScheduledRootBounds432 J K κmin D
  let E:=C.lower+C.upper+1+actualOldNativeScheduledC3ComplexCap432 J K κmin D
  actualHistoryUniformShrinkWidth432 (actualOldNativeScheduledC3ComplexWidth432 J K κmin D)
    ((Nat.factorial (Fintype.card HistThree):ℝ)*E^(Fintype.card HistThree)) ((C.lower/2)^(Fintype.card HistThree))

def actualOldNativeC3ContourInverseCap432(J K:ℕ)(κmin D:ℝ):ℝ:=
  let C:=actualOldNativeC3ScheduledRootBounds432 J K κmin D
  let E:=C.lower+C.upper+1+actualOldNativeScheduledC3ComplexCap432 J K κmin D
  (Nat.factorial (Fintype.card HistThree):ℝ)*(max E 1)^(Fintype.card HistThree)/(((C.lower/2)^(Fintype.card HistThree))/2)

theorem actualOldNativeC3ScheduledContourSafe432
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
    let B:=actualOrdinaryC3 S step row
    let w:=actualOldNativeScheduledC3ComplexWidth432 J step.J κmin D
    let v:=actualOldNativeC3ContourWidth432 J step.J κmin D
    0<v∧v≤w/2∧
    ∀p∈actualHistoryComplexBox432 v,∀t:ℝ,
      (((row.complementRoot.lower/2)^(Fintype.card HistThree))/2)≤
        ‖(actualOldNativeRootContourMatrix432 B row.complementRoot.lower row.complementRoot.upper p t).det‖∧
      ∀i j,‖(actualOldNativeRootContourMatrix432 B row.complementRoot.lower row.complementRoot.upper p t)⁻¹ i j‖≤
        actualOldNativeC3ContourInverseCap432 J step.J κmin D:=by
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
  let V:=actualOldNativeScheduledC3ComplexCap432 J K κmin D
  have hσ:0≤σ:=(actualOldNativeC3StageSigmaPositive432 J κmin D).le
  have hσ':0≤σ':=(actualOldNativeC3StageSigmaPositive432 K κmin D).le
  have hSpec:=actualOldNativeC3ScheduledPositive432 J steps step hA hJ hOdd hL hK hJK hKJ
    κmin hmin hκ hκs D hD hDen hBlock
  have h0:∀i,((0:HistMomentum) i).im=0∧|((0:HistMomentum) i).re|≤Real.pi:=by
    intro i;simp [Real.pi_pos.le]
  have hm:0<C.lower:=(hSpec 0 h0).1
  let I:HistThree:=⟨{0,1,2},by decide⟩
  have hmM:C.lower≤C.upper:=((hSpec 0 h0).2.1 I).trans ((hSpec 0 h0).2.2.1 I)
  have hCap:=actualOldNativeUniformC3ComplexCap432 J steps step hA hJ hOdd hL hK hJK hKJ
    κmin σ σ' γ hmin hκ hκs hσ hσ' C D hD hDen
  have hw:0<w:=hCap.1
  have hEntry:∀p∈actualHistoryComplexBox432 w,∀i j,‖B p i j‖≤V:=hCap.2.1
  have h0w:(0:HistMomentum)∈actualHistoryComplexBox432 w:=by intro i;simp;exact ⟨by positivity,hw⟩
  have hV:0≤V:=(norm_nonneg _).trans (hEntry 0 h0w I I)
  have hCell:=actualOldNativeC3UniformCell432 J steps step hA hJ hOdd hL hK hJK hKJ
    κmin σ σ' γ hmin hκ hκs hσ hσ' C
  have hWW:w≤W:=actualOldNativeDoubleLiftWidthLe432 W hCell.1
  have hW1:W≤1/100:=(min_le_left _ _).trans (min_le_left _ _)
  have hwπ:w≤Real.pi/2:=by linarith [hWW,hW1,Real.pi_gt_three]
  have hA':∀p∈actualHistoryComplexBox432 w,∀i j,DifferentiableAt ℂ (fun q=>B q i j) p:=
    fun p hp i j=>hCell.2.1 p (actualOldNativeThinBoxMono432 _ _ hWW p hp) i j
  have hSeam:ActualOldNativeMatrixSeam432 B w:=fun p i hp hq=>
    hCell.2.2 p i (actualOldNativeThinBoxMono432 _ _ hWW p hp) (actualOldNativeThinBoxMono432 _ _ hWW _ hq)
  let hHerm:∀p,(∀i,(p i).im=0∧|(p i).re|≤Real.pi)→(B p).IsHermitian:=
    fun p hp=>actualHistC3HermitianReal432 F γ p (fun i=>(hp i).1)
  have hSpec':∀p hp,∀i,C.lower≤(hHerm p hp).eigenvalues i∧(hHerm p hp).eigenvalues i≤C.upper:=
    fun p hp i=>⟨(hSpec p hp).2.1 i,(hSpec p hp).2.2.1 i⟩
  exact actualOldNativeRootContourUniformSafe432 B C.lower C.upper w V hm hmM hw hwπ hV hA' hEntry hSeam hHerm hSpec'

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeC3ScheduledContourSafe432
