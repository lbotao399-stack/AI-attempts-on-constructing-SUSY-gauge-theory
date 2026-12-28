import MatrixBand
import XuGap.NativeMagneticActualCoercivity947

/-!
# Transfer of the genuine smooth magnetic inequalities

The smooth lower estimates below are obtained on the cover, with
its actual seam equations, unprojected Dirac rows and all three
physical colors. The remaining approximation assumptions concern
norm loss and Dirac consistency of a reconstruction of a grid row.
No Fredholm or continuum-kernel cardinality assumption occurs.
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open MeasureTheory
open XuGap.MagneticSpin947 XuGap.MagneticPhysicalProductFloor947 XuGap.MagneticNegativeProductFloor947
open XuGap.MagneticPhysicalScalarSlices947 XuGap.MagneticLandauFiniteFubini947
open XuGap.MagneticLandauNormIdentity947 XuGap.MagneticMixedDerivatives947
open XuGap.MagneticDiracAnticommutator947 XuGap.MagneticCoverDescent947
open XuGap.MagneticPhysicalSeam947 XuGap.MagneticNegativeFlux947 XuGap.MagneticRealPlaneFloor947
open XuGap.MagneticNeutralPhysicalSlot947 XuGap.MagneticLandauFubini947
open XuGap.MagneticNeutralPhysicalFloor947 XuGap.NativeMagneticUnperturbedOpposite947
open XuGap.NativeMagneticPhysicalFloor947
open XuGap.ActualFiniteSU2OverlapU01 (Op)

structure SmoothColors where
  p : MagCoord → Spin
  q : MagCoord → Spin
  z : MagCoord → Spin
  hp : ContDiff ℝ 2 p
  hq : ContDiff ℝ 2 q
  hz : ContDiff ℝ 2 z
  sp : ∀ i x, p (x+e i) = phase 1 2 i x • p x
  sq : ∀ i x, q (x+e i) = negativePhase 1 2 i x • q x
  sz : ∀ i x, z (x+e i) = z x

def residualSq (s : SmoothColors) : ℝ :=
  (∫ y, ‖descend s.p y - groundSpin 1 2 (by norm_num) (by norm_num) s.p y‖^2
     ∂(magMeasure.prod magMeasure)) +
  (∫ y, ‖descend s.q y - negGroundSpin 1 2 (by norm_num) (by norm_num) s.q y‖^2
     ∂(magMeasure.prod magMeasure)) +
  2 * (∫ y, ‖descend s.z y - neutralConstant s.z‖^2 ∂(magMeasure.prod magMeasure))

def diracSq (s : SmoothColors) : ℝ :=
  chargedEnergy s.p + negativeEnergy s.q +
  2 * (∫ y, ‖descend (D 0 0 0 1 s.z) y + descend (D 0 0 2 3 s.z) y‖^2
     ∂(magMeasure.prod magMeasure))

theorem smooth_floor (s : SmoothColors) :
    Real.sqrt (4*Real.pi) * Real.sqrt (residualSq s) ≤ Real.sqrt (diracSq s) := by
  have a := physical_product_floor 1 2 (by norm_num) (by norm_num) s.p s.hp s.sp
  have b := negative_product_floor 1 2 (by norm_num) (by norm_num) s.q s.hq s.sq
  have c := neutral_physical_floor s.z s.hz s.sz
  have h : min (planeFloor 1) (planeFloor 2) = 4*Real.pi := by
    unfold planeFloor
    norm_num
    rw [min_eq_left (by linarith [Real.pi_pos])]
    ring
  rw [h] at a b
  have g : 4*Real.pi ≤ (2*Real.pi)^2 := by nlinarith [Real.pi_gt_three]
  have z : 0 ≤ (∫ y, ‖descend s.z y - neutralConstant s.z‖^2
      ∂(magMeasure.prod magMeasure)) := integral_nonneg fun _ => sq_nonneg _
  have z' := (mul_le_mul_of_nonneg_right g z).trans c
  rw [← Real.sqrt_mul (by positivity)]
  apply Real.sqrt_le_sqrt
  unfold residualSq diracSq chargedEnergy negativeEnergy
  linarith only [a,b,z']

def actualFloor (ε δ : ℝ) : Prop :=
  0 < ε ∧ 0 < δ ∧ δ ≤ 1 ∧ δ ≤ Real.sqrt (4*Real.pi) ∧
  ∀ s : SmoothOpposite, δ * ‖s.original‖ ≤ ‖s.d0 + ε • s.vActual‖

theorem fixed_perturbation : ∃ ε δ : ℝ, actualFloor ε δ := by
  obtain ⟨ε,d,he,hd,h⟩ := SmoothOpposite.physical_coercivity_uniform
  refine ⟨ε,min (min d 1) (Real.sqrt (4*Real.pi)),he, by positivity,
    (min_le_left _ _).trans (min_le_right _ _), min_le_right _ _, ?_⟩
  intro s
  exact (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _))
    (norm_nonneg _)).trans (h s)

theorem floor_transfer {n : ℕ} [NeZero n] {δ a b u t r s : ℝ}
    (hu : 0 ≤ u) (ht : 0 ≤ t) (delay : δ*a ≤ 1) (small : δ*a+b ≤ δ/2)
    (pos : 0 < δ) (floorBound : δ*r ≤ s)
    (mass : u - a*((n:ℝ)*t+u) ≤ r) (test : s ≤ 2*(n:ℝ)*t+b*u) :
    δ/(6*(n:ℝ))*u ≤ t := by
  have hn : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ (by positivity)).mpr
  linarith only [mul_le_mul_of_nonneg_left mass pos.le, floorBound, test,
    mul_le_mul_of_nonneg_right delay (mul_nonneg hn.le ht),
    mul_le_mul_of_nonneg_right small hu]

variable {n : ℕ} [NeZero n]

def smoothTest (n : ℕ) (a b u t : ℝ) : Prop :=
  ∃ s : SmoothColors, u - a*((n:ℝ)*t+u) ≤ Real.sqrt (residualSq s) ∧
    Real.sqrt (diracSq s) ≤ 2*(n:ℝ)*t+b*u

def oppositeTest (n : ℕ) (ε a b u t : ℝ) : Prop :=
  ∃ s : SmoothOpposite, u - a*((n:ℝ)*t+u) ≤ ‖s.original‖ ∧
    ‖s.d0 + ε • s.vActual‖ ≤ 2*(n:ℝ)*t+b*u

theorem unperturbed_floor {ε δ a b : ℝ} (floorBound : actualFloor ε δ)
    (delay : δ*a ≤ 1) (small : δ*a+b ≤ δ/2)
    (u t : Fields n) (test : smoothTest n a b ‖u‖ ‖t‖) :
    δ/(6*(n:ℝ))*‖u‖ ≤ ‖t‖ := by
  obtain ⟨s,mass,consistency⟩ := test
  have h := (mul_le_mul_of_nonneg_right floorBound.2.2.2.1
    (Real.sqrt_nonneg (residualSq s))).trans (smooth_floor s)
  exact floor_transfer (norm_nonneg u) (norm_nonneg t) delay small floorBound.2.1 h mass consistency

theorem perturbed_floor {ε δ a b : ℝ} (floorBound : actualFloor ε δ)
    (delay : δ*a ≤ 1) (small : δ*a+b ≤ δ/2)
    (u t : Fields n) (test : oppositeTest n ε a b ‖u‖ ‖t‖) :
    δ/(6*(n:ℝ))*‖u‖ ≤ ‖t‖ := by
  obtain ⟨s,mass,consistency⟩ := test
  exact floor_transfer (norm_nonneg u) (norm_nonneg t) delay small floorBound.2.1
    (floorBound.2.2.2.2 s) mass consistency

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.smooth_floor
#print axioms XuGap.MagneticGrid.fixed_perturbation
#print axioms XuGap.MagneticGrid.floor_transfer
#print axioms XuGap.MagneticGrid.unperturbed_floor
#print axioms XuGap.MagneticGrid.perturbed_floor
