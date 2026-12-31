import ChargeLimit.FlatKernel

/-! A stencil of the reflected sum costs one fixed volume near
all collisions together, and a small factor on the rest. -/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology ContDiff
namespace ChargeLimit.Flat
open VacuumSign
variable {K n m p : ℕ} {s t h R J C D L M ρ : ℝ}
variable {A B U : ℝ → ℝ → ℝ} {f g P : ℝ → ℝ}
variable {φ ψ χ ζ : Profile} {j g₄ G : Current}

namespace WordKernel
variable (d : WordKernel j K m ρ C D)
include d

theorem estimate (hc : Continuous χ) (hk : HasCompactSupport χ) (hb : ∀ z, |χ z| ≤ L)
    (hh : h ∈ Ioc (0:ℝ) 1) :
    |Δ m h (read χ j) 0| ≤
      volume.real (nearBall ρ) * (L*((2^m-1)*(C*h⁻¹^K))) + mass χ * (D*h^m) := by
  let c := L*((2^m-1)*(C*h⁻¹^K))
  have hm : MeasurableSet (nearBall ρ) := Metric.isClosed_closedBall.measurableSet
  have hi : Integrable ((nearBall ρ).indicator (fun _ => c)) :=
    (integrableOn_const (C:=c) measure_closedBall_lt_top.ne).integrable_indicator hm
  have hw := (hc.integrable_of_hasCompactSupport (μ:=volume) hk).abs.mul_const (D*h^m)
  have hu := (diff_integral (μ:=volume) (u:=fun r z => χ z * j r z)
    (t:=0) (n:=m) hh.1.le (fun _ hr => test_integrable ⟨hc,hk⟩ (d.slice hr.1))).2
  unfold VacuumSign.read
  rw [hu,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hi.add hw) ?_).trans_eq ?_
  · exact Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact d.point hh hb z
  simp only [Pi.add_apply]
  rw [integral_add hi hw,integral_indicator hm,setIntegral_const,smul_eq_mul,
    integral_mul_const]
  rfl

theorem extrapolate (hc : Continuous χ) (hk : HasCompactSupport χ) (hb : ∀ z, |χ z| ≤ L)
    (hh : h ∈ Ioc (0:ℝ) 1) (ht : h ≤ t) (hm : 0 < m) (q : Hankel (read χ j)) :
    read χ j t ≤
      volume.real (nearBall ρ) * (L*((2^m-1)*(C*h⁻¹^K))) + mass χ * (D*h^m) := by
  refine (q.extrapolate (d.tail hc hk) hm hh.1 ht).trans ?_
  have he := d.estimate hc hk hb hh
  have hz : read χ j 0 = 0 := by simp [VacuumSign.read,d.start]
  rw [predict,hz,zero_sub]
  exact (neg_le_abs _).trans he

end WordKernel
end ChargeLimit.Flat
