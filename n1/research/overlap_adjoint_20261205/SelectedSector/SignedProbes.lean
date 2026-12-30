import SelectedSector.ReceiveProbes

/-! The common probes require no pure state or quotient representative.
The first argument stays at the positive spatial site. Swapping the
arguments changes the fields and preserves both coordinates. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H}
variable {W L : Type} [AddCommGroup W] [Module ℂ W] [Group L] [TopologicalSpace L]
    {F : ContinuumFields S.resolution (Bool × W)}

def rayPair (F : ContinuumFields S.resolution (Bool × W))
    (x : Spatial) (u w : W) : EnergyPair.Probes S :=
  fun l _ h => orderedProbe F u w (Real.exp l • x) (Real.exp l • (-x)) h

def alternating (F : ContinuumFields S.resolution (Bool × W))
    (x : Spatial) (s v : W) : EnergyPair.Probes S :=
  fun l σ h j => (rayPair F x v s l σ h j).plus ((rayPair F x s v l σ h j).scaled (-1))

def gradientProbe (F : ContinuumFields S.resolution (Bool × W))
    (x : Spatial) (s v : W) : EnergyPair.Probes S :=
  fun l σ h j => (alternating F x s v l σ h j).scaled (Real.exp l)

def currentProbe (F : ContinuumFields S.resolution (Bool × W))
    (x : Spatial) (s a : W) : EnergyPair.Probes S :=
  fun l σ h j => (rayPair F x a s l σ h j).plus (rayPair F x s a l σ h j)

def curlProbe (F : ContinuumFields S.resolution (Bool × W))
    (x : Spatial) (s a v b : W) : EnergyPair.Probes S :=
  fun l σ h j => ((alternating F x s b l σ h j).plus
    (currentProbe F x a v l σ h j)).scaled (Real.exp l)

def differenceProbe (F : ContinuumFields S.resolution (Bool × W))
    (A : EnergyPair.Probes S) (w : ℝ → W) (t : ℝ) {σ : ℝ} (h : 0 < σ) (j : ℕ) :
    CoreField S.resolution.smooth :=
  (A (-t) σ h j).plus ((originProbe F (w t) h j).scaled (-1))

def CommonEstimate (F : ContinuumFields S.resolution (Bool × W))
    (x : Spatial) (A : EnergyPair.Probes S) (w : ℝ → W) : Prop :=
  ∃ (m : ℕ) (b δ : ℝ), 0 < δ ∧ ∀ᶠ t in atTop,
    ∃ (σ : ℝ) (h : 0 < σ) (φ : ContDiffBump (0:ℝ)),
      6*(σ+φ.rOut) < ‖Real.exp (-t) • (-x) - Real.exp (-t) • x‖ ∧
      ∀ n, ∀ ε : ℝ, 0 < ε → ∃ᶠ j in atTop,
        ‖S.dampedCut m ((differenceProbe F A w t h j).corner physicalUnit) n‖ ≤
          b * Real.exp (-δ*t) + ε

#print axioms XuGap.SelectedSector.rayPair
#print axioms XuGap.SelectedSector.alternating
#print axioms XuGap.SelectedSector.gradientProbe
#print axioms XuGap.SelectedSector.currentProbe
#print axioms XuGap.SelectedSector.curlProbe
#print axioms XuGap.SelectedSector.differenceProbe
#print axioms XuGap.SelectedSector.CommonEstimate
end XuGap.SelectedSector
