import WindowJets.Completed
import Mathlib.Analysis.Calculus.BumpFunction.Basic

/-! Localize the smooth extension within any prescribed neighborhood. This changes none of the measured values or derivatives on a smaller neighborhood. -/
namespace XuGap.WindowJets
noncomputable section
open scoped BigOperators

open Matrix ActualPrincipalGramSpectral851 ActualPrincipalPathPower851
open ActualResolventExponential851 ActualPhysicalWindowResidual851 ActualSelectedCovarianceDerived851
open ActualPhysicalWindowDecay851 ActualRowColQuadratic851
variable {G I : Type} [Fintype G] [Fintype I] [DecidableEq G] [DecidableEq I]
    {d : G → G → ℝ} {ρ σ m M P Q B : ℝ} {A R : Matrix G G ℝ}
open scoped ContDiff
open Filter Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ℕ} {u : E} {t D : ℝ} {f g : E → ℝ}

variable {U : E → Matrix G G ℝ} {L : Matrix G G ℝ}


open WickJets

theorem protect [HasContDiffBump E] {p : E → Prop} (ok : ∀ᶠ w in 𝓝 u, p w) (K : ℕ) :
    ∃ c : E → E, ContDiff ℝ K c ∧ c =ᶠ[𝓝 u] id ∧ ∀ w, p (c w) := by
  obtain ⟨a,ha,b⟩ := Metric.mem_nhds_iff.mp ok
  let k : ContDiffBump u := ⟨a/2,a,by positivity,by linarith⟩
  let c := fun w => u + k w • (w-u)
  refine ⟨c,contDiff_const.add (k.contDiff.smul (contDiff_id.sub contDiff_const)),?_,?_⟩
  · filter_upwards [k.eventuallyEq_one] with w hw
    simp [c,hw]
  intro w
  apply b
  rw [Metric.mem_ball,dist_eq_norm]
  simp only [c,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg k.nonneg]
  by_cases e : dist w u < a
  · exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) k.le_one)
      (by rwa [dist_eq_norm] at e)
  rw [k.zero_of_le_dist (not_lt.mp e),zero_mul]
  exact ha

variable {c : E → E} (hc : ContDiff ℝ K c) (eq : c =ᶠ[𝓝 u] id)

include hc eq in
theorem local_price (p : priced K u D P f) : priced K u D P (fun w => f (c w)) := by
  have e : (fun w => f (c w)) =ᶠ[𝓝 u] f := eq.fun_comp f
  exact ⟨p.1.comp hc,fun i hi => by rw [(e.iteratedFDeriv ℝ i).eq_of_nhds]; exact p.2 i hi⟩

include hc eq in
theorem local_mark (p : marked K u t D P f) : marked K u t D P (fun w => f (c w)) := by
  have e : (fun w => f (c w)) =ᶠ[𝓝 u] f := eq.fun_comp f
  exact ⟨local_price hc eq p.plain,fun i lo hi => by
    rw [(e.iteratedFDeriv ℝ i).eq_of_nhds]; exact p.active i lo hi⟩

end
end XuGap.WindowJets
#print axioms XuGap.WindowJets.protect
#print axioms XuGap.WindowJets.local_price
#print axioms XuGap.WindowJets.local_mark
