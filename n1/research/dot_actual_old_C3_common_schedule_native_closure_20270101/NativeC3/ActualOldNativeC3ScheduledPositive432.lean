import ActualOldNativeC3RangeFromOriginalBudgets432
import ActualOldNativeC3ScheduledAdjacentRows432
import ActualOldNativeUniformCpreRealDisplacement432
import ActualOldNativeC3UniformCell432
import ActualHistoryC3SpectralInterval432

/-! Actual before-L complete positive C3 spectral source on the
literal admitted old ordinary history. The row's σ values are the
single shared stage schedule, γ and contour interval depend solely
on adjacent numerical indices, κmin and the universal Div constant.
No independent positive C3 or contour-root premise. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Set MeasureTheory
open scoped Matrix BigOperators ComplexOrder Matrix.Norms.Elementwise

def actualOldNativeC3ScheduledRange432 (K:ℕ)(κmin D:ℝ):ℝ:=
  actualOldC3ResponseRangeLower432 K κmin (actualOldNativeC3StageSigma432 K κmin D)

def actualOldNativeC3ScheduledCpreCap432 (J K:ℕ)(κmin D:ℝ):ℝ:=
  actualOldNativeCpreCap432 J K κmin (actualOldNativeC3StageSigma432 J κmin D)
    (actualOldNativeC3StageSigma432 K κmin D) D

def actualOldNativeC3ScheduledDerivCap432 (J K:ℕ)(κmin D:ℝ):ℝ:=
  8*actualOldNativeC3ScheduledCpreCap432 J K κmin D /
    actualOldNativeCpreWidth432 J K κmin (actualOldNativeC3StageSigma432 J κmin D)
      (actualOldNativeC3StageSigma432 K κmin D)

def actualOldNativeC3ScheduledGamma432 (J K:ℕ)(κmin D:ℝ):ℝ:=
  actualHistC3Gamma432 (actualOldNativeC3ScheduledRange432 K κmin D)
    (actualOldNativeC3ScheduledCpreCap432 J K κmin D)
    (actualOldNativeC3ScheduledDerivCap432 J K κmin D)

def actualOldNativeC3ScheduledRootBounds432 (J K:ℕ)(κmin D:ℝ):ActualRootBounds where
  lower:=actualOldNativeC3ScheduledRange432 K κmin D/2
  upper:=actualOldNativeC3ScheduledRange432 K κmin D/2+1+
    (Fintype.card HistThree:ℝ)*(actualOldNativeC3ScheduledCpreCap432 J K κmin D+
      actualOldNativeC3ScheduledGamma432 J K κmin D*(Fintype.card (HistFace 4):ℝ)*actualOldHistUniformDEntry432^2)

def actualOldNativeC3CompleteScheduledRow432 (J K:ℕ)(κmin D:ℝ):ActualOrdinaryRowConstants:=
  actualOldNativeC3ScheduledAdjacentRows432 J K κmin D
    (actualOldNativeC3ScheduledGamma432 J K κmin D)
    (actualOldNativeC3ScheduledRootBounds432 J K κmin D)

theorem actualOldNativeC3ScheduledPositive432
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
    let B:=actualOrdinaryC3 S step row
    let hH:=(actualHistC3HermitianReal432 (actualOrdinaryFstar S step row) row.γ3 p (fun i=>(hp i).1))
    0<row.complementRoot.lower ∧
    (∀i,row.complementRoot.lower≤hH.eigenvalues i) ∧
    (∀i,hH.eigenvalues i≤row.complementRoot.upper) ∧
    (actualOrdinaryC3root S step row p)ᴴ*actualOrdinaryC3root S step row p=B p:=by
  let K:=step.J
  let σ:=actualOldNativeC3StageSigma432 J κmin D
  let σ':=actualOldNativeC3StageSigma432 K κmin D
  let S:=actualOldDiagonalHistory432 steps
  let row:=actualOldNativeC3CompleteScheduledRow432 J K κmin D
  let B:=actualOrdinaryC3 S step row
  let C:=row.complementRoot
  let F:=actualOrdinaryFstar S step row
  let m:=actualOldNativeC3ScheduledRange432 K κmin D
  let c:=actualOldNativeC3ScheduledCpreCap432 J K κmin D
  let d:=actualOldNativeC3ScheduledDerivCap432 J K κmin D
  let γ:=actualOldNativeC3ScheduledGamma432 J K κmin D
  let v:=actualOldNativeCpreWidth432 J K κmin σ σ'
  let w:=actualOldNativeFstarUniformWidth432 J K κmin σ σ'
  let Q:=actualOldHistUniformDEntry432
  have hSchedule:=actualOldNativeC3ScheduledAdjacentBudgets432 J K step.L κmin D γ C
    hJ hK hJK hKJ hmin step.hL hBlock
  have hσ:0≤σ:=hSchedule.1
  have hσ':0≤σ':=hSchedule.2.1
  have hRange:∀q,(∀i,(q i).im=0∧|(q i).re|≤Real.pi)→∀u:HistTwo→ℂ,
      m*actualHistVecNormSq432 (histDnext 2 q*ᵥu)≤
      actualHistVecQuad432 (actualC3FromDefect F 0 q) (histDnext 2 q*ᵥu):=by
    intro q hq u
    exact actualOldNativeC3RangeFromOriginalBudgets432 J steps step hA hJ hOdd hL hK hJK hKJ
      κmin σ σ' hmin hκ hκs hσ hσ' C D hD hDen _ hSchedule.2.2.1 le_rfl
      hSchedule.2.2.2.1 hSchedule.2.2.2.2 q hq u
  have hcap:=actualOldNativeUniformCpreUniformCap432 J steps step hA hJ hOdd hL hK hJK hKJ
      κmin σ σ' hmin hκ hκs hσ hσ' C D hD hDen
  have hv:0<v:=hcap.1
  have hEntry:∀q,(∀i,(q i).im=0∧|(q i).re|≤Real.pi)→∀i j,‖actualC3FromDefect F 0 q i j‖≤c:=by
    intro q hq i j
    have hqv:q∈actualHistoryComplexBox432 v:=fun a=>⟨(hq a).2.trans_lt (by linarith),by simp [(hq a).1,hv]⟩
    exact hcap.2.1 q hqv i j
  have h0:∀i,((0:HistMomentum) i).im=0∧|((0:HistMomentum) i).re|≤Real.pi:=by intro i;simp [Real.pi_pos.le]
  have hc:0≤c:=(norm_nonneg _).trans (hEntry 0 h0 ⟨{0,1,2},by decide⟩ ⟨{0,1,2},by decide⟩)
  have hd:0≤d:=by change 0≤8*c/v;positivity
  have hm:0<m:=actualOldC3ResponseRangeLowerPositive432 K κmin σ' hmin hσ'
  have hγ:0≤γ:=actualHistC3GammaNonneg432 m c d hm hc hd
  have hDisp:=actualOldNativeUniformCpreRealDisplacement432 J steps step hA hJ hOdd hL hK hJK hKJ
    κmin σ σ' hmin hκ hκs hσ hσ' C D hD hDen
  have hDiff:∀q,(∀i,(q i).im=0∧|(q i).re|≤Real.pi)→
    (∀i,|(q i).re|≤actualHistC3NearRadius432 m d)→∀i j,
    ‖(actualC3FromDefect F 0 q-actualC3FromDefect F 0 0) i j‖≤d*actualHistC3NearRadius432 m d:=by
    intro q hq hnear i j
    have hn:‖q‖≤actualHistC3NearRadius432 m d:=by
      apply (pi_norm_le_iff_of_nonneg (actualHistC3NearRadiusPositive432 m d hm hd).le).mpr
      intro a
      have he:q a=((q a).re:ℂ):=Complex.ext rfl (hq a).1
      rw [he,Complex.norm_real,Real.norm_eq_abs]
      exact hnear a
    exact (hDisp q (fun a=>⟨(hq a).2,(hq a).1⟩) i j).trans (mul_le_mul_of_nonneg_left hn hd)
  have hcell:=actualOldNativeC3UniformCell432 J steps step hA hJ hOdd hL hK hJK hKJ
    κmin σ σ' 0 hmin hκ hκs hσ hσ' C
  have hw:0<w:=hcell.1
  have h0w:(0:HistMomentum)∈actualHistoryComplexBox432 w:=by intro i;simp;exact ⟨by positivity,hw⟩
  have hContinuous:ContinuousAt (actualC3FromDefect F 0) 0:=by
    apply continuousAt_pi.mpr
    intro i
    apply continuousAt_pi.mpr
    intro j
    exact (hcell.2.1 0 h0w i j).continuousAt
  have hPSD:=actualHistC3UniformPositiveFromBudgets432 F m c d hm hc hd hContinuous hRange hEntry hDiff p hp
  have hQ:0≤Q:=by unfold Q actualOldHistUniformDEntry432;positivity
  have hpNum:ActualHistoryNumericalCube432 p:=fun a=>⟨(hp a).2.trans (by linarith),by simp [(hp a).1]⟩
  have hDnext:∀a i,‖histDnext 3 p a i‖≤Q:=actualOldHistUniformDnextEntryUpper432 3 p hpNum
  have hSpec:=actualHistC3SpectralRootInterval432 F p (fun i=>(hp i).1) γ (m/2) c Q
    (by positivity) hγ hc hQ hPSD (hEntry p hp) hDnext
  have hH:=actualHistC3HermitianReal432 F γ p (fun i=>(hp i).1)
  have hLow:∀i,m/2≤hH.eigenvalues i:=hSpec.1
  have hHigh:∀i,hH.eigenvalues i≤C.upper:=hSpec.2.1
  have hGram:=actualPositiveContourRootGram432 (m/2) C.upper (actualC3FromDefect F γ) p
    (by positivity) hH hLow hHigh
  change 0<C.lower∧(∀i,C.lower≤hH.eigenvalues i)∧(∀i,hH.eigenvalues i≤C.upper)∧
    (actualOrdinaryC3root S step row p)ᴴ*actualOrdinaryC3root S step row p=B p
  exact ⟨by change 0<m/2;positivity,hLow,hHigh,hGram⟩

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeC3ScheduledPositive432
