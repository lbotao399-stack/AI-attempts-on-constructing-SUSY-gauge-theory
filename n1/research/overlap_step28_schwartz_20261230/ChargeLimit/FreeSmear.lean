import ChargeLimit.FreeProfile
import ChargeLimit.FreeColors

/-! The point kernel becomes a continuous, compactly supported
integrand on the separated pair. In particular, the Bochner
integral is finite, real and strictly positive for these probes. -/
noncomputable section
open Paper MeasureTheory Filter Complex Set
open scoped Real Topology ComplexConjugate
namespace ChargeLimit.Free
open Tubes

def region (g : Test) := tsupport (reflect g) ×ˢ tsupport g
def weight (g : Test) (p : Pair) := reflect g p.1 * g p.2
def integrand (g : Test) (p : Pair) := weight g p * pair p
def mean (g : Test) : ℂ := ∫ p, integrand g p
def density (g : Test) (p : Pair) : ℝ :=
  (g (theta p.1)).re * (g p.2).re * (3 / (π^4 * ‖p.1-p.2‖^6))

variable {g : Test}

lemma weight_continuous (g : Test) : Continuous (weight g) :=
  ((reflect g).continuous.comp continuous_fst).mul (g.continuous.comp continuous_snd)

lemma weight_support {p : Pair} (hp : p ∉ region g) : weight g p = 0 := by
  by_cases h₁ : p.1 ∈ tsupport (reflect g)
  · have h₂ : p.2 ∉ tsupport g := fun h => hp ⟨h₁,h⟩
    rw [weight,image_eq_zero_of_notMem_tsupport h₂,mul_zero]
  · rw [weight,image_eq_zero_of_notMem_tsupport h₁,zero_mul]

variable (h : Probe g)
include h

lemma Probe.region_compact : IsCompact (region g) :=
  (reflect_compact h.compact).isCompact.prod h.compact.isCompact

lemma Probe.integrand_eq (p : Pair) : integrand g p = (density g p:ℂ) := by
  rw [integrand,weight,reflect_apply,pair_eq,h.value (theta p.1),h.value p.2]
  simp [density]

lemma Probe.integrand_continuous : Continuous (integrand g) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  by_cases hp : p ∈ region g
  · have hn : (π:ℂ)^4 * (‖p.1-p.2‖:ℂ)^6 ≠ 0 := by
      have := h.distance hp
      exact_mod_cast (show π^4 * ‖p.1-p.2‖^6 ≠ (0:ℝ) from by positivity)
    unfold integrand
    simp_rw [pair_eq]
    exact (weight_continuous g).continuousAt.mul (continuousAt_const.div (by fun_prop) hn)
  · apply (continuousAt_const (y:=(0:ℂ))).congr_of_eventuallyEq
    filter_upwards [h.region_compact.isClosed.isOpen_compl.mem_nhds hp] with q hq
    rw [integrand,weight_support hq,zero_mul]

lemma Probe.integrand_compact : HasCompactSupport (integrand g) := by
  apply h.region_compact.of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ h.region_compact.isClosed
  intro p hp
  by_contra hc
  exact hp (by rw [integrand,weight_support hc,zero_mul])

lemma Probe.integrable : Integrable (integrand g) :=
  h.integrand_continuous.integrable_of_hasCompactSupport h.integrand_compact

lemma Probe.mean_eq : mean g = ((∫ p, density g p):ℝ) := by
  simp_rw [mean,h.integrand_eq,integral_complex_ofReal]

lemma Probe.density_integral_pos : 0 < ∫ p, density g p := by
  have he : (fun p => (integrand g p).re) = density g :=
    funext fun p => by rw [h.integrand_eq,ofReal_re]
  have hc : Continuous (density g) := he ▸ continuous_re.comp h.integrand_continuous
  have hk : HasCompactSupport (density g) := by
    rw [← he]
    exact h.integrand_compact.comp_left rfl
  obtain ⟨x,hx⟩ := h.positive
  apply hc.integral_pos_of_hasCompactSupport_nonneg_nonzero (x:=(theta x,x)) hk
  · intro p
    have ha := h.nonneg (theta p.1)
    have hb := h.nonneg p.2
    change 0 ≤ density g p
    unfold density
    positivity
  · have hm : x ∈ tsupport g := subset_tsupport g (show g x ≠ 0 by intro hz; simp [hz] at hx)
    have hn : theta x - x ≠ 0 := by
      intro he'
      have ht := h.time x hm
      have hr := congrArg (fun z : X => z 3) (sub_eq_zero.mp he')
      simp only [theta_time] at hr
      linarith
    simp only [density,theta_twice]
    positivity

theorem Probe.mean_ne : mean g ≠ 0 := by
  rw [h.mean_eq]
  exact_mod_cast h.density_integral_pos.ne'

end ChargeLimit.Free
