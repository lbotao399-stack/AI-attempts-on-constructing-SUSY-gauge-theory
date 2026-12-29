import ObserverFour
import ObserverEvent

/-! The covariance bound needs only signed, linear four-slot expectations
and the nonnegative complete readings. No quadratic estimate for a
sharp spectral pair is assumed. -/

noncomputable section
open Finset MeasureTheory
open scoped ComplexConjugate
namespace XuGap.ObserverRank
set_option maxHeartbeats 1200000

variable {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]

theorem complex_variance (s : Ω → ℂ) (m : ℂ) (hs : Integrable s ν)
    (hm : (∫ ω, s ω ∂ν) = m) (h2 : Integrable (fun ω => ‖s ω‖^2) ν) :
    (∫ ω, ‖s ω-m‖^2 ∂ν) = (∫ ω, ‖s ω‖^2 ∂ν) - ‖m‖^2 := by
  have hm' := (hs.mul_const (conj m)).re
  have eq : (fun ω => ‖s ω-m‖^2) =
      fun ω => ‖s ω‖^2+‖m‖^2 - 2*RCLike.re (s ω*conj m) := by
    funext ω
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_sub,
      Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq]
    rfl
  have ha : Integrable (fun ω => ‖s ω‖^2 + ‖m‖^2) ν := h2.add (integrable_const _)
  rw [eq,integral_sub ha (hm'.const_mul (2:ℝ)),
    integral_add h2 (integrable_const _),integral_const_mul,integral_re (hs.mul_const _),
    integral_mul_const,hm,Complex.mul_conj]
  change (∫ ω, ‖s ω‖^2 ∂ν) + (∫ _ω, ‖m‖^2 ∂ν) - 2 * (↑(Complex.normSq m) : ℂ).re = _
  rw [Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  simp
  ring

theorem variance_bound (s w : Ω → ℂ) (p : Ω → ℝ) (m : ℂ) (hs : Integrable s ν)
    (hm : (∫ ω, s ω ∂ν) = m) (h2 : Integrable (fun ω => ‖s ω‖^2) ν)
    (hw : Integrable w ν) (hp : Integrable p ν)
    (hc : ∀ ω, ‖s ω‖^2 ≤ (w ω).re + p ω) :
    (∫ ω, ‖s ω-m‖^2 ∂ν) ≤ ‖(∫ ω, w ω ∂ν) - m*conj m‖ + ∫ ω, p ω ∂ν := by
  rw [complex_variance ν s m hs hm h2]
  have hi := integral_mono h2 (hw.re.add hp) hc
  change (∫ ω, ‖s ω‖^2 ∂ν) ≤ (∫ ω, RCLike.re (w ω) + p ω ∂ν) at hi
  rw [integral_add hw.re hp,integral_re hw] at hi
  have h := Complex.re_le_norm ((∫ ω, w ω ∂ν) - m*conj m)
  rw [Complex.sub_re,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq] at h
  change (∫ ω, ‖s ω‖^2 ∂ν) ≤ (∫ ω, w ω ∂ν).re + ∫ ω, p ω ∂ν at hi
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]
  linarith

variable {ι : Type*} [Fintype ι]

theorem four_slot_variance (s : Ω → ι → ℂ) (w : Ω → ι → ι → ℂ) (p : Ω → ι → ι → ℝ)
    (m : ℂ) (hs : Integrable (fun ω => ∑ i, s ω i) ν)
    (hm : (∫ ω, ∑ i, s ω i ∂ν) = m)
    (h2 : Integrable (fun ω => ‖∑ i, s ω i‖^2) ν)
    (hw : Integrable (fun ω => ∑ i, ∑ j, w ω i j) ν)
    (hp : Integrable (fun ω => ∑ i, ∑ j, p ω i j) ν)
    (hc : ∀ ω i j, 2 * ‖w ω i j - s ω i * conj (s ω j)‖ ≤ p ω i j + p ω j i) :
    (∫ ω, ‖(∑ i, s ω i)-m‖^2 ∂ν) ≤
      ‖(∫ ω, ∑ i, ∑ j, w ω i j ∂ν) - m*conj m‖ + ∫ ω, ∑ i, ∑ j, p ω i j ∂ν := by
  apply variance_bound ν _ _ _ m hs hm h2 hw hp
  intro ω
  exact summed_interlaced _ _ _ (hc ω)

#print axioms XuGap.ObserverRank.complex_variance
#print axioms XuGap.ObserverRank.variance_bound
#print axioms XuGap.ObserverRank.four_slot_variance

end XuGap.ObserverRank
