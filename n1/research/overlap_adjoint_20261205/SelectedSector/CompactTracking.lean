import SelectedSector.LiteralLabel
import SelectedSector.CornerLimit

/-! Each pair carries its original spatial order. The full signed
reading will be formed from these exact images. -/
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
open NativeSchwartz
variable {W L : Type} [AddCommGroup W] [Module ℂ W] [Group L] [TopologicalSpace L]
    {F : ContinuumFields S.resolution (Bool × W)}
    {M : Bool × W → OriginalU06HeatFamily851 S}
    {U : Raw C.spectrum W L}
    {hGen : IsTranslationGenerator S 0 (F.susy.P 0)}
    (h : Links C U M hGen)

include h in
theorem Links.corner (i : Bool × W) (f : SpaceTest) (n : ℕ) :
    OperatorRead C ((F.smear i f).corner physicalUnit (1+(n:ℝ)))
      ((U.fields.smear i f).corner physicalUnit (1+(n:ℝ))) := by
  rw [CoreField.corner,CoreField.corner,show (1+(n:ℝ)) * (physicalUnit:ℝ) = 1+n from mul_one _]
  exact (h.cut n).mul (h.input i f n)

include h in
theorem Links.origin (u : W) {σ : ℝ} (hσ : 0 < σ) (n j : ℕ) :
    OperatorRead C ((originProbe F u hσ j).corner physicalUnit (1+(n:ℝ)))
      ((originProbe U.fields u hσ j).corner physicalUnit (1+(n:ℝ))) := by
  simp only [originProbe,CoreField.corner_plus,Pi.add_apply]
  exact (h.corner _ _ n).add (h.corner _ _ n)

include h in
theorem Links.displaced (u w : W) (x y : Spatial)
    (p q : Bool) {σ : ℝ} (hσ : 0 < σ) (n j : ℕ) :
    OperatorRead C ((displacedPair F u w x y p q hσ j).corner physicalUnit (1+(n:ℝ)))
      ((displacedPair U.fields u w x y p q hσ j).corner physicalUnit (1+(n:ℝ))) :=
  h.product _ _ _ _ (actualTestShift_compact _ (spacetimeBump_compact _) _) n

include h in
theorem Links.ordered (u w : W) (x y : Spatial) {σ : ℝ} (hσ : 0 < σ) (n j : ℕ) :
    OperatorRead C ((orderedProbe F u w x y hσ j).corner physicalUnit (1+(n:ℝ)))
      ((orderedProbe U.fields u w x y hσ j).corner physicalUnit (1+(n:ℝ))) := by
  have a (p q : Bool) := h.displaced u w x y p q hσ n j
  simp only [orderedProbe,CoreField.corner_plus,Pi.add_apply]
  exact ((a false false).add (a false true)).add ((a true false).add (a true true))

#print axioms XuGap.SelectedSector.Links.corner
#print axioms XuGap.SelectedSector.Links.origin
#print axioms XuGap.SelectedSector.Links.displaced
#print axioms XuGap.SelectedSector.Links.ordered
end XuGap.SelectedSector
