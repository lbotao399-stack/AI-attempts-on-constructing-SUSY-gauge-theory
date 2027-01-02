import SelectedSector.EnergyColumns
import XuGap.ActualCompactAdjointRow
import XuGap.PlacedCore
import XuGap.ChartMotion

/-! The output of either input column is unrestricted. Multiplying
two doubly compressed smears would discard the intermediate high
energies. The left column is the actual formal adjoint. -/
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

theorem product_corner (A D : CoreField S.resolution.smooth) (c : ℝ) :
    (A.product D).corner physicalUnit c =
      ContinuousLinearMap.adjoint (A.reverse.inputOp c) * D.inputOp c := by
  apply ContinuousLinearMap.ext
  intro y
  apply ext_inner_left ℂ
  intro x
  rw [CoreField.corner_value,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.adjoint_inner_right,CoreField.input_value,CoreField.input_value]
  rw [show c * (physicalUnit:ℝ) = c from mul_one c]
  exact (A.reverse.formal ((S.input c).includeBand x) (D.act ((S.input c).includeBand y))).symm

theorem shift_act {ι : Type} {G : ContinuumFields S.resolution ι}
    (t : Translates S G) (i : ι) (f : SpaceTest)
    (hf : HasCompactSupport (⇑f : Momentum → ℂ)) (x : Spatial) :
    ((G.smear i f).placed physicalUnit x).act =
      (G.smear i (actualTestShift (spaceVector x) f)).act := by
  unfold CoreField.placed
  simp only [physicalUnit,inv_one,one_smul]
  apply LinearMap.ext
  intro y
  obtain ⟨u,rfl⟩ := (S.shiftSymmetry (spaceVector x)).V.surjective y
  change (S.shiftSymmetry _).V.conj _ _ = _
  rw [LinearEquiv.conj_apply_apply,LinearEquiv.symm_apply_apply]
  exact t i f hf _ u

theorem same_corner {A D : CoreField S.resolution.smooth}
    (h : A.act = D.act) (c : ℝ) : A.corner physicalUnit c = D.corner physicalUnit c := by
  apply ContinuousLinearMap.ext
  intro y
  apply ext_inner_left ℂ
  intro x
  rw [CoreField.corner_value,CoreField.corner_value,h]

open NativeSchwartz
variable {W L : Type} [AddCommGroup W] [Module ℂ W] [Group L] [TopologicalSpace L]
    {F : ContinuumFields S.resolution (Bool × W)}
    {M : Bool × W → OriginalU06HeatFamily851 S}
    {U : Raw C.spectrum W L}
    {hGen : IsTranslationGenerator S 0 (F.susy.P 0)}
    (h : Links C U M hGen)

include h in
theorem Links.reverse_input (i : Bool × W) (f : SpaceTest)
    (hf : HasCompactSupport (⇑f : Momentum → ℂ)) (n : ℕ) :
    OperatorRead C ((F.smear i f).reverse.inputOp (1+(n:ℝ)))
      ((U.fields.smear i f).reverse.inputOp (1+(n:ℝ))) := by
  have eq {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
      {J : JointSpectrum Y} (G : ContinuumFields J.resolution (Bool × W)) (c : ℝ) :
      (G.smear i f).reverse.inputOp c =
        (G.smear (G.conjugate i) (actualCompConjugated f)).inputOp c := by
    apply ContinuousLinearMap.ext
    intro y
    rw [CoreField.input_value,CoreField.input_value,CoreField.reverse]
    exact congrArg (fun A : Module.End ℂ J.resolution.smooth =>
      (A ((J.input c).includeBand y) : Y)) (actualCompactSmear_back G i f hf)
  rw [eq F,eq U.fields,h.star]
  exact h.input _ _ n

include h in
theorem Links.product (i j : Bool × W) (f g : SpaceTest)
    (hf : HasCompactSupport (⇑f : Momentum → ℂ)) (n : ℕ) :
    OperatorRead C (((F.smear i f).product (F.smear j g)).corner physicalUnit (1+(n:ℝ)))
      (((U.fields.smear i f).product (U.fields.smear j g)).corner physicalUnit (1+(n:ℝ))) := by
  rw [product_corner,product_corner]
  exact (h.reverse_input i f hf n).adjoint.mul (h.input j g n)

#print axioms XuGap.SelectedSector.product_corner
#print axioms XuGap.SelectedSector.shift_act
#print axioms XuGap.SelectedSector.same_corner
#print axioms XuGap.SelectedSector.Links.reverse_input
#print axioms XuGap.SelectedSector.Links.product
end XuGap.SelectedSector
