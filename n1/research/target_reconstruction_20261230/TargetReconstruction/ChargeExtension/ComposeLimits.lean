import TargetReconstruction.ChargeExtension.Nodes
import TargetReconstruction.ChargeDomain.Scale

set_option linter.unusedSectionVars false

namespace TargetReconstruction.Extension.Compose
open Filter Complex Paper Charge Cone
open scoped Topology InnerProductSpace
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {T : Theory V}
  {E : Module.End ℂ T.domain} {x : ℕ → T.domain} {ψ : T.domain}

/-- Convergence in every energy norm on the common domain. -/
def Converges (E : Module.End ℂ T.domain) (x : ℕ → T.domain) (ψ : T.domain) : Prop :=
  ∀ k, Tendsto (fun n => coord E k (x n)) atTop (𝓝 (coord E k ψ))

/-- Each output energy norm is controlled by some input energy norm. -/
def Controlled (E q : Module.End ℂ T.domain) : Prop :=
  ∀ k, ∃ (j : ℕ) (C : ℝ), ∀ ψ, ‖coord E k (q ψ)‖ ≤ C * ‖coord E j ψ‖

/-- The zeroth energy norm gives Hilbert convergence. -/
theorem Converges.hilbert (hx : Converges E x ψ) :
    Tendsto (fun n => (x n : T.H)) atTop (𝓝 (ψ : T.H)) := by
  simpa only [coord_zero] using hx 0

/-- Linear maps with energy bounds preserve convergence in all energy norms. -/
theorem Converges.map (hx : Converges E x ψ) {q : Module.End ℂ T.domain}
    (hq : Controlled E q) : Converges E (fun n => q (x n)) (q ψ) := by
  intro k
  obtain ⟨j, C, hb⟩ := hq k
  have ht := (tendsto_iff_norm_sub_tendsto_zero.mp (hx j)).const_mul C
  rw [mul_zero] at ht
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) ht
  simpa only [map_sub] using hb (x n - ψ)

/-- The cone estimate bounds the difference of momenta by the first energy norm. -/
theorem momentum_bound (W : Wightman o T) (R : Regular T) (he : IsEnergy T E)
    (μ : Fin 4) (u v : T.domain) :
    ‖T.momentum μ u - T.momentum μ v‖ ≤ ‖coord E 1 u - coord E 1 v‖ := by
  have h := (axis_bounds (rep W) W.spectrum (fun i => grad_gen R (u - v) (Cone.unit i)) μ).2
  rw [← energy_eq R he] at h
  rw [Theory.momentum, Theory.momentum, HasDerivAt.deriv (grad_gen R u (Cone.unit μ)),
    HasDerivAt.deriv (grad_gen R v (Cone.unit μ)), ← smul_sub, norm_smul, norm_neg, norm_I,
    one_mul, ← map_sub]
  simpa only [coord, LinearMap.comp_apply, pow_one, map_sub, sub_apply,
    Submodule.subtype_apply, Submodule.coe_sub] using h

/-- The momentum of an approximating sequence converges in the Hilbert space. -/
theorem Converges.momentum (hx : Converges E x ψ) (W : Wightman o T) (R : Regular T)
    (he : IsEnergy T E) (μ : Fin 4) :
    Tendsto (fun n => T.momentum μ (x n)) atTop (𝓝 (T.momentum μ ψ)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact squeeze_zero (fun _ => norm_nonneg _) (fun n => momentum_bound W R he μ (x n) ψ)
    (tendsto_iff_norm_sub_tendsto_zero.mp (hx 1))

/-- Regularity gives a single energy operator for field bounds and diagonal word approximation. -/
theorem scale (W : Wightman o T) (R : Regular T) :
    ∃ E : Module.End ℂ T.domain, IsEnergy T E ∧
      (∀ v f, Controlled E (T.field v f)) ∧
      ∀ ψ, ∃ x : ℕ → Algebra.Core T, Converges E (fun n => (x n).val) ψ := by
  obtain ⟨E, he, hf, hd⟩ := R.bounds
  refine ⟨E, he, ?_, ?_⟩
  · intro v f k
    obtain ⟨N, hN⟩ := hf v
    obtain ⟨C, s, hs⟩ := hN k
    exact ⟨k + N, C * s.sup (schwartzSeminormFamily ℂ Space ℂ) f, hs f⟩
  intro ψ
  have approx (n : ℕ) : ∃ u : Algebra.Core T,
      ‖coord E n (ψ - u.val)‖ < 1 / ((n : ℝ) + 1) := by
    obtain ⟨χ, hχ, hb⟩ := hd (Algebra.vac W).val rfl ψ n (1 / ((n : ℝ) + 1)) (by positivity)
    refine ⟨⟨χ, ?_⟩, hb⟩
    refine Submodule.span_mono ?_ hχ
    rintro _ ⟨w, _, rfl⟩
    exact ⟨w, _, rfl, fun _ _ => trivial, rfl⟩
  choose x hx using approx
  refine ⟨x, fun k => tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_
    tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [eventually_ge_atTop k] with n hn
  rw [norm_sub_rev, ← map_sub]
  exact (increasing W R he _ hn).trans (hx n).le

end
end TargetReconstruction.Extension.Compose
