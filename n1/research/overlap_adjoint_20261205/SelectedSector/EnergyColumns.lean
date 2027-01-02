import SelectedSector.OperatorRead
import XuGap.SmoothInput

/-! The last band includes the upper energy endpoint. The uniform
physical window counts that endpoint once, even at an atom. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

open scoped CompactlySupported
variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {S : JointSpectrum H} {B : ℕ → H →L[ℂ] H} {v : ℕ → K} {r : ℕ → ℕ → ℕ}
    {hMem : ∀ f : C_c(FourMomentum,ℝ), S.read (actualCompactRealSymbol f) ∈ closure (range B)}
    {C : ActualRNClosureSpectrum S B v r hMem}

omit [CompleteSpace H] in
theorem cut_bands (S : JointSpectrum H) (n : ℕ) :
    S.cut (1+(n:ℝ)) = ∑ j ∈ Finset.range (n+1), S.resolution.band j := by
  induction n with
  | zero => simp [originalRNPhysicalBandCut851]
  | succ n ih =>
    rw [Finset.sum_range_succ,← ih,originalRNPhysicalBandCut851,if_neg (Nat.succ_ne_zero _)]
    push_cast
    rw [add_comm 1 (n:ℝ),add_comm 1 ((n:ℝ)+1),add_sub_cancel]

theorem register_input (S : JointSpectrum H) (A : CoreField S.resolution.smooth)
    (T : ActualRNFullFieldRegister S.resolution) (ha : A.act = T.act) (n : ℕ) :
    A.inputOp (1+(n:ℝ)) =
      ∑ j ∈ Finset.range (n+1), T.cols j * S.resolution.band j := by
  apply ContinuousLinearMap.ext
  intro u
  have he : (S.input (1+(n:ℝ))).includeBand u =
      ∑ j ∈ Finset.range (n+1), originalRNPhysicalBandCore851 S j u := by
    apply Subtype.ext
    change S.cut _ u = _
    rw [cut_bands,ContinuousLinearMap.sum_apply,Submodule.coe_sum]
    rfl
  rw [CoreField.input_value,he,ha,map_sum,Submodule.coe_sum,ContinuousLinearMap.sum_apply]
  exact Finset.sum_congr rfl fun j _ => T.onBand j u

open NativeSchwartz
variable {W L : Type} [AddCommGroup W] [Module ℂ W] [Group L] [TopologicalSpace L]
    {F : ContinuumFields S.resolution (Bool × W)}
    {M : Bool × W → OriginalU06HeatFamily851 S}
    {U : Raw C.spectrum W L}
    {hGen : IsTranslationGenerator S 0 (F.susy.P 0)}
    (h : Links C U M hGen)

include h in
theorem Links.cut (n : ℕ) :
    OperatorRead C (S.cut (1+(n:ℝ))) (C.spectrum.cut (1+(n:ℝ))) := by
  rw [cut_bands,cut_bands]
  exact originalRNReadEq_sum851 B C.R C.addClosed C.smulClosed C.addLaw C.smulLaw _ _ _
    (fun j _ => h.band j)

include h in
theorem Links.input (i : Bool × W) (f : SpaceTest) (n : ℕ) :
    OperatorRead C ((F.smear i f).inputOp (1+(n:ℝ))) ((U.fields.smear i f).inputOp (1+(n:ℝ))) := by
  rw [register_input S _ (originalU06RNFullRegister851 (M i) f)
    ((h.original i f).trans (originalU06RNFullRegister_act851 _ _).symm),
    register_input C.spectrum _ (U.F.forward i f) rfl]
  exact originalRNReadEq_sum851 B C.R C.addClosed C.smulClosed C.addLaw C.smulLaw _ _ _
    (fun j _ => originalRNReadEq_mul851 B C.R C.mulClosed C.mulLaw (h.read i f j) (h.band j))

#print axioms XuGap.SelectedSector.cut_bands
#print axioms XuGap.SelectedSector.register_input
#print axioms XuGap.SelectedSector.Links.cut
#print axioms XuGap.SelectedSector.Links.input
end XuGap.SelectedSector
