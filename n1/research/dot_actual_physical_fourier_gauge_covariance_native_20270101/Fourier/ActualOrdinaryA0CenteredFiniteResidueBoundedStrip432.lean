import ActualOrdinaryA0CommonLiftStrip432

/-! Literal centered digit family of the actual fixed-cell A0 gauge symbol.
The physical offset formula is exactly value mod L minus floor((L-1)/2).
One common admitted fixed-history strip, compact smaller box, and finite
actual L^4 residues ×16 scalar entries give a genuine common bound before
any Fourier read, independent of the physical period. Not an all-history
quantitative strip, not the fermion compression resolvent. -/
namespace Step17Source.Occupied.HardTwo
noncomputable section
open Set XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators Matrix Matrix.Norms.Elementwise
def actualA0CenteredResidueLift432 (step:ActualOrdinaryHistoryStep)(r:HistAlias step.L):LiftVector:=
  fun i=>((r i).val:ℤ)-(((step.L-1)/2:ℕ):ℤ)
def actualA0PhysicalResidueDigit432 (step:ActualOrdinaryHistoryStep){n:ℕ}(x:Fin 4→ZMod n):HistAlias step.L:=
  fun i=>⟨(x i).val%step.L,Nat.mod_lt _ step.hL⟩
theorem actualA0PhysicalResidueLiftFormula432 (step:ActualOrdinaryHistoryStep){n:ℕ}(x:Fin 4→ZMod n)(i:Fin 4):
    actualA0CenteredResidueLift432 step (actualA0PhysicalResidueDigit432 step x) i=
      ((x i).val%step.L:ℤ)-(((step.L-1)/2:ℕ):ℤ):=rfl
def actualA0FiniteResidueClosedBox432(v:ℝ):Set HistMomentum:=
  {p|∀i,|(p i).re|≤Real.pi+v∧|(p i).im|≤v}
theorem actualA0FiniteResidueClosedBoxCompact432(v:ℝ)(hv:0≤v):
    IsCompact (actualA0FiniteResidueClosedBox432 v):=by
  apply (isCompact_closedBall (0:HistMomentum) (Real.pi+2*v)).of_isClosed_subset
  · have he:actualA0FiniteResidueClosedBox432 v=
        ⋂i:Fin 4,({p:HistMomentum| |(p i).re|≤Real.pi+v} ∩
          {p:HistMomentum| |(p i).im|≤v}) :=by ext p; simp [actualA0FiniteResidueClosedBox432]
    rw [he]
    apply isClosed_iInter
    intro i
    exact (isClosed_le ((Complex.continuous_re.comp (continuous_apply i)).abs)
        continuous_const).inter
      (isClosed_le ((Complex.continuous_im.comp (continuous_apply i)).abs) continuous_const)
  · intro p hp
    change dist p (0:HistMomentum)≤Real.pi+2*v
    apply (dist_pi_le_iff (by positivity)).2
    intro i
    have h:=Complex.norm_le_abs_re_add_abs_im (p i)
    simp only [Pi.zero_apply,dist_zero_right]
    exact h.trans (by linarith [(hp i).1,(hp i).2])

def ActualA0CenteredResidueBoundedStrip432 (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep):Prop:=
  ∃v C:ℝ,0<v∧0≤C∧∀r:HistAlias step.L,
    (∀p∈actualHistoryComplexBox432 v,AnalyticAt ℂ
      (actualA0ComplexCellSymbol432 S step (actualA0CenteredResidueLift432 step r)) p)∧
    (∀p axis,p∈actualHistoryComplexBox432 v→
      actualHistoryMomentumTranslate432 p (Pi.single axis 1)∈actualHistoryComplexBox432 v→
      actualA0ComplexCellSymbol432 S step (actualA0CenteredResidueLift432 step r)
        (actualHistoryMomentumTranslate432 p (Pi.single axis 1))=
      actualA0ComplexCellSymbol432 S step (actualA0CenteredResidueLift432 step r) p)∧
    (∀p∈actualHistoryComplexBox432 v,∀i j:Fin 4,
      ‖actualA0ComplexCellSymbol432 S step (actualA0CenteredResidueLift432 step r) p i j‖≤C)

theorem actualA0CenteredResidueBoundedStripFromCommon432
    (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)
    (hStrip:ActualA0CommonLiftStrip432 S step):ActualA0CenteredResidueBoundedStrip432 S step:=by
  classical
  obtain ⟨w,hw,_,hS⟩:=hStrip
  let v:=w/2
  have hv:0<v:=by dsimp [v];positivity
  have hvw:v<w:=by dsimp [v];linarith
  have hClosed:actualA0FiniteResidueClosedBox432 v⊆actualHistoryComplexBox432 w:=by
    intro p hp i
    exact ⟨(hp i).1.trans_lt (by linarith),(hp i).2.trans_lt hvw⟩
  have hsub:actualHistoryComplexBox432 v⊆actualHistoryComplexBox432 w:=by
    intro p hp i
    exact ⟨lt_trans (hp i).1 (by linarith),lt_trans (hp i).2 hvw⟩
  let T:=HistAlias step.L×Fin 4×Fin 4
  let f:=fun (t:T)(p:HistMomentum)=>
    actualA0ComplexCellSymbol432 S step (actualA0CenteredResidueLift432 step t.1) p t.2.1 t.2.2
  have hAnal:∀t:T,∀p∈actualHistoryComplexBox432 w,AnalyticAt ℂ (f t) p:=by
    intro t p hp
    exact (analyticAt_pi_iff.mp (analyticAt_pi_iff.mp ((hS _).1 p hp) t.2.1)) t.2.2
  have hDiff:∀t:T,DifferentiableOn ℂ (f t) (actualHistoryComplexBox432 w):=
    fun t p hp=>(hAnal t p hp).differentiableAt.differentiableWithinAt
  have hBound:∀t:T,∃C:ℝ,0≤C∧∀p∈actualHistoryComplexBox432 v,‖f t p‖≤C:=by
    intro t
    have hCont:ContinuousOn (fun p=>‖f t p‖) (actualA0FiniteResidueClosedBox432 v):=
      ((hDiff t).continuousOn.mono hClosed).norm
    obtain ⟨D,hD⟩:BddAbove ((fun p=>‖f t p‖) '' actualA0FiniteResidueClosedBox432 v):=
      ((actualA0FiniteResidueClosedBoxCompact432 v hv.le).image_of_continuousOn hCont).bddAbove
    refine ⟨max D 0,le_max_right _ _,?_⟩
    intro p hp
    exact (hD ⟨p,(fun k=>⟨(hp k).1.le,(hp k).2.le⟩),rfl⟩).trans (le_max_left _ _)
  choose D hD0 hD using hBound
  let C:=∑t:T,D t
  have hC:0≤C:=Finset.sum_nonneg (fun t _=>hD0 t)
  refine ⟨v,C,hv,hC,fun r=>⟨?_,?_,?_⟩⟩
  · intro p hp
    exact (hS _).1 p (hsub hp)
  · intro p axis hp hq
    exact (hS _).2 p axis (hsub hp) (hsub hq)
  · intro p hp i j
    let t:T:=(r,i,j)
    exact (hD t p hp).trans (Finset.single_le_sum (fun u _=>hD0 u) (Finset.mem_univ t))
theorem actualFlagshipBareA0CenteredResidueBoundedStrip432
    (steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hL:∀s∈steps,1<s.L)(hOdd:∀s∈steps,s.L%2=1)(hκ:∀s∈steps,0<s.κ)
    (hL':1<step.L)(hOdd':step.L%2=1)(hJ:0<step.J)(hκ':0<step.κ):
    ActualA0CenteredResidueBoundedStrip432 (actualOrdinaryBareDiagonalHistory432 steps) step:=
  actualA0CenteredResidueBoundedStripFromCommon432 _ step
    (actualFlagshipBareA0CommonLiftStrip432 steps step hL hOdd hκ hL' hOdd' hJ hκ')

theorem actualHardTwoA0CenteredResidueBoundedStrip432
    (steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hL:∀s∈steps,1<s.L)(hOdd:∀s∈steps,s.L%2=1)(hκ:∀s∈steps,0<s.κ)
    (hL':1<step.L)(hOdd':step.L%2=1)(hJ:0<step.J)(hκ':0<step.κ):
    ActualA0CenteredResidueBoundedStrip432 (actualDiagonalHistory steps) step:=
  actualA0CenteredResidueBoundedStripFromCommon432 _ step
    (actualHardTwoA0CommonLiftStrip432 steps step hL hOdd hκ hL' hOdd' hJ hκ')

end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualA0PhysicalResidueLiftFormula432
#print axioms Step17Source.Occupied.HardTwo.actualA0CenteredResidueBoundedStripFromCommon432
#print axioms Step17Source.Occupied.HardTwo.actualFlagshipBareA0CenteredResidueBoundedStrip432
#print axioms Step17Source.Occupied.HardTwo.actualHardTwoA0CenteredResidueBoundedStrip432
