import SelectedSector.Chart
import SelectedSector.ProductCorner
import EnergyPair.Samples

/-! A quotient representative need not carry the chosen literal
label. Their actions agree for every complex compact test, including
the spatial translates used in both orders of each product. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H}
variable {W L : Type} [AddCommGroup W] [Module ℂ W] [Group L] [TopologicalSpace L]
    {F : ContinuumFields S.resolution (Bool × W)}
variable {Q bar : Fin 2 → Module.End ℂ W} {s : W} {J : Current Q bar s}
    {Z : ContinuumSector S L (Bool × W)}
    (N : Laws J Z.fields)

theorem Laws.complex_label (p : Bool) (u : N.Space Z) (f : SpaceTest)
    (hf : HasCompactSupport (⇑f : Momentum → ℂ)) :
    (Z.fields.smear ((N.chart Z).label p u) f).act =
      (Z.fields.smear (p,N.equiv Z u) f).act := by
  rw [← (N.chart Z).sample f hf p u]
  change (N.fields Z).smear (actualChartTest f).1 p u +
    Complex.I • (N.fields Z).smear (actualChartTest f).2 p u = _
  rw [N.read,N.read,(actualChartTest_eq f hf).1,(actualChartTest_eq f hf).2]
  exact actualPhysicalCompactSmear_split Z _ f hf

theorem Laws.placed_label (t : Translates S Z.fields)
    (p : Bool) (u : N.Space Z) (f : SpaceTest) (hf : HasCompactSupport (⇑f : Momentum → ℂ))
    (x : Spatial) :
    ((Z.fields.smear ((N.chart Z).label p u) f).placed physicalUnit x).act =
      (Z.fields.smear (p,N.equiv Z u) (actualTestShift (spaceVector x) f)).act := by
  rw [shift_act t _ _ hf]
  exact N.complex_label p u _ (actualTestShift_compact f hf _)

def originProbe (F : ContinuumFields S.resolution (Bool × W)) (u : W)
    {σ : ℝ} (hσ : 0 < σ) (j : ℕ) : CoreField S.resolution.smooth :=
  let f := spacetimeBump (shortBump hσ j)
  (F.smear (false,u) f).plus (F.smear (true,u) f)

def displacedPair (F : ContinuumFields S.resolution (Bool × W))
    (u v : W) (x y : Spatial) (p q : Bool)
    {σ : ℝ} (hσ : 0 < σ) (j : ℕ) : CoreField S.resolution.smooth :=
  let f := spacetimeBump (shortBump hσ j)
  (F.smear (p,u) (actualTestShift (spaceVector x) f)).product
    (F.smear (q,v) (actualTestShift (spaceVector y) f))

def orderedProbe (F : ContinuumFields S.resolution (Bool × W))
    (u v : W) (x y : Spatial) {σ : ℝ} (hσ : 0 < σ) (j : ℕ) :
    CoreField S.resolution.smooth :=
  let A := fun p q => displacedPair F u v x y p q hσ j
  ((A false false).plus (A false true)).plus ((A true false).plus (A true true))

theorem Laws.pair_label (t : Translates S Z.fields) (u v : N.Space Z)
    (x y : Spatial) (p q : Bool) {σ : ℝ} (hσ : 0 < σ) (j : ℕ) :
    (EnergyPair.tagged (N.chart Z) u v x y p q hσ j).act =
      (displacedPair Z.fields (N.equiv Z u) (N.equiv Z v) x y p q hσ j).act := by
  simp only [EnergyPair.tagged,displacedPair,CoreField.product,
    N.placed_label t _ _ _ (spacetimeBump_compact _)]

#print axioms XuGap.SelectedSector.Laws.complex_label
#print axioms XuGap.SelectedSector.Laws.placed_label
#print axioms XuGap.SelectedSector.originProbe
#print axioms XuGap.SelectedSector.displacedPair
#print axioms XuGap.SelectedSector.orderedProbe
#print axioms XuGap.SelectedSector.Laws.pair_label
end XuGap.SelectedSector
