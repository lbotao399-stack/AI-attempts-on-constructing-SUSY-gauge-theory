import SelectedSector.CompactFlux
import SelectedSector.PulseDecompose

/-! All pointwise hypotheses are local to the fixed period. The compact profile is held fixed in the Ward identity. The dilated profile is used in the reflected square. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

structure CurrentProfile where
  ζ : EuclideanSpace ℝ (Fin 3) → ℝ
  χ : EuclideanSpace ℝ (Fin 3) → ℝ
  compact : HasCompactSupport ζ
  supported : HasCompactSupport χ
  continuous : Continuous ζ
  continuousχ : Continuous χ
  flat : ∀ z, ‖z‖ ≤ 1 → ζ z = 1
  range : ∀ z, ζ z ∈ Icc (0:ℝ) 1
  symmetric : ∀ z, ζ (-z) = ζ z
  even : ∀ z, χ (-z) = χ z

structure CurrentWindow (P : CurrentProfile) (u C : ℝ) where
  g : ℕ → ℝ → EuclideanSpace ℝ (Fin 3) → ℝ
  ward : CompactFlux (fun t => ∫ z, P.ζ z * g 0 t z)
  side : ∀ t ∈ Ioc (0:ℝ) (1/2), |ward.side t| ≤ C
  unit : ∀ z, |P.χ z - 1| ≤ C*‖z‖^2
  volume : (∫ z, |P.χ z|) ≤ C
  slices : ∀ t ∈ Icc ((u^4)⁻¹) (8*(u^4)⁻¹), Continuous (g 0 t)
  regular : ∀ t ∈ Icc 0 (8*(u^4)⁻¹), Continuous (fun z => (1-P.ζ z) * g 0 t z)
  inversion : ∀ z, 1 ≤ ‖z‖ → g 0 0 (-z) = -g 0 0 z
  near : ∀ t ∈ Icc ((u^4)⁻¹) (8*(u^4)⁻¹), ∀ z, P.ζ z ≠ 0 →
    |g 0 t z| * ((u^4)⁻¹ + ‖z‖)^7 ≤ C*u
  outer : ∀ z, 1 ≤ ‖z‖ → P.χ ((u^5)⁻¹ • z) ≠ 0 →
    (∀ k < 4, ∀ t ∈ Icc 0 (8*(u^4)⁻¹),
      HasDerivAt (fun y => g k y z) (g (k+1) t z) t) ∧
    ∀ t ∈ Icc 0 (8*(u^4)⁻¹), |g 4 t z| ≤ C

variable {P : CurrentProfile} {u C : ℝ} (W : CurrentWindow P u C)

def CurrentWindow.full (t : ℝ) :=
  ∫ z, P.χ ((u^5)⁻¹ • z) * W.g 0 t z

def CurrentWindow.outside (t : ℝ) :=
  ∫ z, P.χ ((u^5)⁻¹ • z) * ((1-P.ζ z)*W.g 0 t z)

theorem CurrentWindow.outside_integrable (hu : 0 < u) (t) (ht : t ∈ Icc 0 (8*(u^4)⁻¹)) :
    Integrable (fun z => P.χ ((u^5)⁻¹ • z) * ((1-P.ζ z)*W.g 0 t z)) :=
  ((P.continuousχ.comp (continuous_id.const_smul ((u^5)⁻¹))).mul (W.regular t ht)).integrable_of_hasCompactSupport
    ((P.supported.comp_smul (show (u^5)⁻¹ ≠ 0 by positivity)).mul_right
      (f':=fun z => (1-P.ζ z)*W.g 0 t z))

#print axioms XuGap.SelectedSector.CurrentProfile
#print axioms XuGap.SelectedSector.CurrentWindow
#print axioms XuGap.SelectedSector.CurrentWindow.full
#print axioms XuGap.SelectedSector.CurrentWindow.outside
#print axioms XuGap.SelectedSector.CurrentWindow.outside_integrable
end XuGap.SelectedSector
