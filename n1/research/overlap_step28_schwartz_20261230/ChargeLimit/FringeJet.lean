import ChargeLimit.SealSetup
import ChargeLimit.ProbeRules
import ChargeLimit.ProbeStamp

/-! Use a single amplitude bound at order zero and a separate derivative scale through order three. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator
namespace ChargeLimit.BoxLaw

open Chart (hessian)
open Laplace.Probe (Jet)
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : E → ℝ}
variable {A B K M : ℝ} {x : E}

lemma compact_jet [FiniteDimensional ℝ E] (hg : ContDiff ℝ ∞ g) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ x, ‖x‖ ≤ 1 → Jet g x M 1 := by
  obtain ⟨M,hM,he⟩ := Laplace.Probe.local_weight
    (g:=fun u : E × ℝ => g u.1) (hg.comp contDiff_fst)
  exact ⟨M,hM,fun x hx => he x hx 0 (by norm_num)⟩

lemma scale_jet (h : Jet g x M 1) (ha : |g x| ≤ A) (hk : 1 ≤ K) (hm : M ≤ A*K) :
    Jet g x A K := by
  have hn := (abs_nonneg _).trans ha
  refine ⟨h.smooth,hn,zero_le_one.trans hk,?_⟩
  intro n hh
  by_cases hz : n = 0
  · subst n
    rwa [norm_iteratedFDeriv_zero,Real.norm_eq_abs,pow_zero,mul_one]
  have hg := h.norm n hh
  rw [one_pow,mul_one] at hg
  exact (hg.trans hm).trans (mul_le_mul_of_nonneg_left (le_self_pow₀ hk hz) hn)

lemma jet_hess (h : Jet g x A K) (y z : E) :
    |hessian g x y z| ≤ A * K^2 * ‖y‖ * ‖z‖ := by
  have hb := h.norm 2 (by decide)
  rw [← norm_iteratedFDeriv_fderiv (n:=1),norm_iteratedFDeriv_one] at hb
  exact ((hessian g x y).le_opNorm z).trans
    (mul_le_mul_of_nonneg_right (((hessian g x).le_opNorm y).trans
      (mul_le_mul_of_nonneg_right hb (norm_nonneg _))) (norm_nonneg _))

end ChargeLimit.BoxLaw
