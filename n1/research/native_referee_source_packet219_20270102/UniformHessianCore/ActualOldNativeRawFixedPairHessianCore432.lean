import ActualOldNativeRawBasedHessianAmbientCore432
/-! Six-dimensional fixed pair Hessian: uniform continuity radius
does not depend on site roster. Directions in the two endpoints only. -/
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
open scoped BigOperators Matrix
noncomputable section
abbrev PairBank432:=Fin 2→Fin 2→ℂ
abbrev PairFrame432:=(Fin 3→ℝ)×(Fin 3→ℝ)
abbrev PairAll432:=PairBank432×PairFrame432

def pairObjective432(A:PairBank432)(z:PairFrame432):ℝ:=
  1-(1/2:ℝ)*traceReal (actualFrameExp z.1*Matrix.of A*actualFrameExp (-z.2))

theorem pairResidualEntrySmooth432(i j:Fin 2):
    ContDiff ℝ ⊤ (fun az:PairAll432=>(actualFrameExp az.2.1*Matrix.of az.1*actualFrameExp (-az.2.2)) i j):=by
  apply actualOldMatrixEntryProductSmooth432
  · intro i j
    apply actualOldMatrixEntryProductSmooth432
    · intro i j
      exact (actualFrameExpEntrySmooth432 i j).comp (contDiff_fst.comp contDiff_snd)
    · intro i j
      change ContDiff ℝ ⊤ (fun az:PairAll432=>az.1 i j)
      exact contDiff_pi.mp (contDiff_pi.mp contDiff_fst i) j
  · intro i j
    exact (actualFrameExpEntrySmooth432 i j).comp ((contDiff_snd.comp contDiff_snd).neg)

theorem pairObjectiveSmooth432:
    ContDiff ℝ ⊤ (fun az:PairAll432=>pairObjective432 az.1 az.2):=by
  unfold pairObjective432
  apply ContDiff.sub contDiff_const
  apply ContDiff.mul contDiff_const
  unfold traceReal Matrix.trace
  have hh:ContDiff ℝ ⊤ (fun az:PairAll432=>∑i:Fin 2,
      (actualFrameExp az.2.1*Matrix.of az.1*actualFrameExp (-az.2.2)) i i):=by
    apply ContDiff.sum
    intro i _
    exact pairResidualEntrySmooth432 i i
  exact Complex.reCLM.contDiff.comp hh

def pairGradient432(A:PairBank432)(z:PairFrame432):PairFrame432→L[ℝ]ℝ:=
  fderiv ℝ (fun zz=>pairObjective432 A zz) z
def pairHessian432(A:PairBank432)(z:PairFrame432):PairFrame432→L[ℝ](PairFrame432→L[ℝ]ℝ):=
  fderiv ℝ (fun zz=>pairGradient432 A zz) z

def pairFrameEmbed432:PairFrame432→L[ℝ]PairAll432:=(0:PairFrame432→L[ℝ]PairBank432).prod (ContinuousLinearMap.id ℝ _)
theorem pairGradientJoint432(A:PairBank432)(z:PairFrame432):
    pairGradient432 A z=(fderiv ℝ (fun az:PairAll432=>pairObjective432 az.1 az.2) (A,z)).comp pairFrameEmbed432:=by
  let P:PairFrame432→PairAll432:=fun z=>(A,z)
  have hP:HasFDerivAt P pairFrameEmbed432 z:=
    (hasFDerivAt_const A z).prodMk (hasFDerivAt_id z)
  have hd:=((pairObjectiveSmooth432).differentiable (by simp) (A,z)).hasFDerivAt
  exact (hd.comp z hP).fderiv

theorem pairGradientJointSmooth432:
    ContDiff ℝ ⊤ (fun az:PairAll432=>pairGradient432 az.1 az.2):=by
  simp_rw [pairGradientJoint432]
  have hf:=pairObjectiveSmooth432.fderiv_right (by simp : (⊤:WithTop ℕ∞)+1≤⊤)
  exact hf.clm_comp contDiff_const

theorem pairHessianJoint432(A:PairBank432)(z:PairFrame432):
    pairHessian432 A z=(fderiv ℝ (fun az:PairAll432=>pairGradient432 az.1 az.2) (A,z)).comp pairFrameEmbed432:=by
  let P:PairFrame432→PairAll432:=fun z=>(A,z)
  have hP:HasFDerivAt P pairFrameEmbed432 z:=
    (hasFDerivAt_const A z).prodMk (hasFDerivAt_id z)
  have hd:=((pairGradientJointSmooth432).differentiable (by simp) (A,z)).hasFDerivAt
  exact (hd.comp z hP).fderiv

theorem pairHessianJointContinuous432:
    Continuous (fun az:PairAll432=>pairHessian432 az.1 az.2):=by
  simp_rw [pairHessianJoint432]
  have hf:ContDiff ℝ ⊤ (fun az:PairAll432=>fderiv ℝ (fun az=>pairGradient432 az.1 az.2) az):=
    pairGradientJointSmooth432.fderiv_right (by simp)
  exact (hf.clm_comp contDiff_const).continuous

abbrev PairRole432:=Fin 3 ⊕ Fin 3
def pairRoleDir432(p:PairRole432):PairFrame432:=
  match p with
  | .inl a => (Pi.single a 1,0)
  | .inr a => (0,Pi.single a 1)
def pairHessianEntries432(A:PairBank432)(z:PairFrame432):PairRole432→PairRole432→ℝ:=
  fun p q=>pairHessian432 A z (pairRoleDir432 q) (pairRoleDir432 p)

theorem pairHessianEntriesContinuous432:
    Continuous (fun az:PairAll432=>pairHessianEntries432 az.1 az.2):=by
  apply continuous_pi
  intro p
  apply continuous_pi
  intro q
  exact (pairHessianJointContinuous432.clm_apply continuous_const).clm_apply continuous_const

end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.pairHessianEntriesContinuous432
