import EuclideanVelocity

/-!
# Exact change of the three spectral multipliers

Restrict to positive time before removing the absolute value. The
middle rate is minus twice the external rate, on the corresponding
spectral support.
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

variable {x : FourMomentum} (y : FourMomentum) {t : ℝ}

theorem external_increment (hx : 0 < x.1) (ht : 0 < (x + t • y).1)
    (p : FourMomentum) (hp : ‖p.2‖ ≤ p.1) (hd : p.1 ≤ d) (he : d ≤ e) :
    external_wave (x + t • y) d p = external_wave x d p * increment (end_speed y e) t p := by
  unfold external_wave increment translationWave timePhase
  rw [abs_of_pos hx,abs_of_pos ht,min_eq_right hd,speed_value y p hp (hd.trans he),
    Complex.ofReal_exp,Complex.ofReal_exp]
  simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,zero_mul,
    zero_add,mul_one,real_inner_smul_left,inner_add_left,← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem middle_increment (hx : 0 < x.1) (ht : 0 < (x + t • y).1)
    (p : FourMomentum) (hp : ‖p.2‖ ≤ p.1) (he : p.1 ≤ e) :
    euclidean_wave (x + t • y) p =
      euclidean_wave x p * increment (fun p => (-2:ℂ) * end_speed y e p) t p := by
  unfold euclidean_wave increment translationWave timePhase
  dsimp only
  rw [abs_of_pos hx,abs_of_pos ht,max_eq_left ((norm_nonneg _).trans hp),
    speed_value y p hp he,Complex.ofReal_exp,Complex.ofReal_exp]
  simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,zero_mul,
    zero_add,mul_one,real_inner_smul_left,inner_add_left,← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem compressed_increment {f g u : FourMomentum → ℂ} (hf : BoundedSymbol f)
    (hg : BoundedSymbol g) (hu : BoundedSymbol u) (d : ℝ)
    (eq : ∀ p : FourMomentum, ‖p.2‖ ≤ p.1 → p.1 ≤ d → g p = f p * u p) :
    J.read g * J.cut d = J.read f * J.cut d * J.read u := by
  unfold JointSpectrum.cut
  rw [← J.mul hg (energySymbol_bounded d),← J.mul hf (energySymbol_bounded d),
    ← J.mul (hf.product (energySymbol_bounded d)) hu]
  apply J.congr (hg.product (energySymbol_bounded d)) ((hf.product (energySymbol_bounded d)).product hu)
  intro p hp
  by_cases hd : p.1 ≤ d
  · simp [energySymbol,hd,eq p hp hd]
  simp [energySymbol,hd]

theorem positive_time (hx : 0 < x.1) : ∀ᶠ t : ℝ in 𝓝 0, 0 < (x + t • y).1 := by
  have h : Continuous (fun t : ℝ => (x+t • y).1) := by fun_prop
  exact h.continuousAt.eventually (lt_mem_nhds (by simpa using hx : 0 < (x+(0:ℝ) • y).1))

theorem external_deriv (hx : 0 < x.1) (he : d ≤ e) :
    HasDerivAt (fun t : ℝ => end_left J (x + t • y) d)
      (end_left J x d * end_generator J y e) 0 := by
  have a := speed_read J y e
  rw [← a.2]
  refine ((increment_deriv J a.1).const_mul (end_left J x d)).congr_of_eventuallyEq ?_
  filter_upwards [positive_time y hx] with t ht
  exact compressed_increment J (external_bounded x d) (external_bounded _ d)
    (increment_bounded a.1 t) d (fun p hp hd => external_increment y hx ht p hp hd he)

def mid_wave (J : JointSpectrum H) (x : FourMomentum) (e : ℝ) :=
  J.read (euclidean_wave x) * J.cut e

theorem middle_deriv (hx : 0 < x.1) (e : ℝ) :
    HasDerivAt (fun t : ℝ => mid_wave J (x + t • y) e)
      (mid_wave J x e * ((-2:ℂ) • end_generator J y e)) 0 := by
  have a := (speed_read J y e).smul (-2)
  rw [← a.2]
  refine ((increment_deriv J a.1).const_mul (mid_wave J x e)).congr_of_eventuallyEq ?_
  filter_upwards [positive_time y hx] with t ht
  exact compressed_increment J (euclidean_bounded x) (euclidean_bounded _)
    (increment_bounded a.1 t) e (fun p hp hd => middle_increment y hx ht p hp hd)

#print axioms XuGap.EnergyUnits.external_increment
#print axioms XuGap.EnergyUnits.middle_increment
#print axioms XuGap.EnergyUnits.compressed_increment
#print axioms XuGap.EnergyUnits.positive_time
#print axioms XuGap.EnergyUnits.external_deriv
#print axioms XuGap.EnergyUnits.middle_deriv
end EnergyUnits
end XuGap
