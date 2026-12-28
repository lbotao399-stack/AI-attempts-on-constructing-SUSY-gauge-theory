import CrossLimit
import XuGap.ChartDirection

/-!
# Infinitesimal motion of the ordered midpoint factors

The earlier site minus the later site is the spatial argument.
For positive time the later point moves through half the Euclidean
time increment and minus half the spatial increment.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits
open Compose UniformGradient
open Continuum (PointFamily Motion Generators Sector Charges)

set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5500

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (J : JointSpectrum H) {d e : ℝ}

def increment (f : FourMomentum → ℂ) (t : ℝ) (p : FourMomentum) :=
  Complex.exp ((t:ℂ) * f p)

theorem increment_bounded {f : FourMomentum → ℂ} (h : BoundedSymbol f) (t : ℝ) :
    BoundedSymbol (increment f t) := by
  obtain ⟨c,hc⟩ := h.2
  refine ⟨Complex.continuous_exp.measurable.comp (h.scale t).1,Real.exp (‖t‖ * c),?_⟩
  intro p
  rw [increment,Complex.norm_exp,Real.exp_le_exp]
  refine (Complex.re_le_norm _).trans ?_
  rw [norm_mul,Complex.norm_real]
  exact mul_le_mul_of_nonneg_left (hc p) (norm_nonneg _)

theorem increment_zero (f : FourMomentum → ℂ) :
    J.read (increment f 0) = 1 := by
  simp only [show increment f 0 = fun _ => 1 from funext fun _ => by simp [increment],J.one]

theorem increment_deriv {f : FourMomentum → ℂ} (h : BoundedSymbol f) :
    HasDerivAt (fun t => J.read (increment f t)) (J.read f) 0 := by
  obtain ⟨c,hc⟩ := h.2
  apply derivative_quadratic (M := c^2)
  have cont : Continuous (fun t : ℝ => ‖t‖*c) := by fun_prop
  filter_upwards [cont.continuousAt.eventually (gt_mem_nhds
    (by simp : ‖(0:ℝ)‖ * c < 1))] with t ht
  rw [← J.sub (increment_bounded h t) (increment_bounded h 0),← Complex.coe_smul,
    ← J.scale _ h,← J.sub ((increment_bounded h t).diff (increment_bounded h 0)) (h.scale _)]
  apply J.cost (((increment_bounded h t).diff (increment_bounded h 0)).diff (h.scale _))
  intro p
  have a : ‖(t:ℂ) * f p‖ ≤ ‖t‖ * c := by
    rw [norm_mul,Complex.norm_real]
    exact mul_le_mul_of_nonneg_left (hc p) (norm_nonneg _)
  simp only [increment,Complex.ofReal_zero,zero_mul,Complex.exp_zero]
  rw [← mul_pow]
  exact (Complex.norm_exp_sub_one_sub_id_le (a.trans (le_of_lt ht))).trans
    (pow_le_pow_left₀ (norm_nonneg _) a 2)

def end_speed (y : FourMomentum) (e : ℝ) (p : FourMomentum) :=
  (1/2:ℂ) * vectorSymbol (jointVector (y.1,0)) e p -
    (Complex.I/2) * vectorSymbol (spaceVector y.2) e p

def end_generator (J : JointSpectrum H) (y : FourMomentum) (e : ℝ) :=
  (1/2:ℂ) • J.vectorMoment (jointVector (y.1,0)) e -
    (Complex.I/2) • J.vectorMoment (spaceVector y.2) e

theorem speed_read (y : FourMomentum) (e : ℝ) :
    ReadsSymbol J (end_generator J y e) (end_speed y e) :=
  ((J.vector_read _ _).smul _).sub ((J.vector_read _ _).smul _)

theorem speed_value (y p : FourMomentum) (hp : ‖p.2‖ ≤ p.1) (he : p.1 ≤ e) :
    end_speed y e p =
      (1/2:ℂ) * ↑(y.1 * p.1) - (Complex.I/2) * ↑⟪y.2,p.2⟫_ℝ := by
  have r (v : Momentum) := (vector_direction v e).2 p hp
  simp only [one_smul,energySymbol,if_pos he,mul_one] at r
  rw [end_speed,r,r,real_inner_comm _ (jointVector p),real_inner_comm _ (jointVector p),
    jointVector_pair,jointVector_pair]
  change (1/2:ℂ) * ↑(y.1 * p.1 + ⟪(0:Spatial),p.2⟫_ℝ) -
    (Complex.I/2) * ↑(0 * p.1 + ⟪y.2,p.2⟫_ℝ) = _
  simp

#print axioms XuGap.EnergyUnits.increment_bounded
#print axioms XuGap.EnergyUnits.increment_zero
#print axioms XuGap.EnergyUnits.increment_deriv
#print axioms XuGap.EnergyUnits.speed_read
#print axioms XuGap.EnergyUnits.speed_value
end EnergyUnits
end XuGap
