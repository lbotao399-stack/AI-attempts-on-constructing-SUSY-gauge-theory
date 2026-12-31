import ChargeLimit.FormMatrix

/-! The first argument absorbs the heat by reflection.
Only the sum of the four squared norms of the moving
second argument needs to be bounded. -/
noncomputable section
open Paper Filter MeasureTheory Set
open scoped Topology InnerProductSpace SchwartzMap
namespace ChargeLimit.Heat
variable {D : Type} [AddCommGroup D] [Module ℂ D]
variable {G : Entries D} {S : ℝ → Three → D → D} {s t r : ℝ}
variable {A B T U : D →ₗ[ℂ] D} {x y : D}
open Complex Physical Flux
variable {q : Action D} {χ : Fin 3} {i : Fin 2}

variable {C : Carrier G} {u v z : C.H}

namespace Gaps

lemma uniform_mul {F : ℝ → ℝ → ℂ} {g : ℝ → ℂ}
    (h : TendstoUniformly F g (𝓝[>] 0)) (c : ℂ) :
    TendstoUniformly (fun t r => c * F t r) (fun r => c * g r) (𝓝[>] 0) :=
  (c • ContinuousLinearMap.id ℂ ℂ).uniformContinuous.comp_tendstoUniformly h

variable (w : ShiftLaw G S)
include w

lemma uniform_inner (v : C.H) (g : ℝ → C.H) (M : ℝ) (h : ∀ r, ‖g r‖ ≤ M) :
    TendstoUniformly (fun t r => ⟪v,w.step C t 0 (g r)⟫_ℂ)
      (fun r => ⟪v,g r⟫_ℂ) (𝓝[>] 0) := by
  refine Metric.tendstoUniformly_iff.mpr fun ε he => ?_
  have ht := ((tendsto_const_nhds (x := v)).sub (w.recovery C v)).norm.mul_const M
  rw [sub_self,norm_zero,zero_mul] at ht
  filter_upwards [eventually_mem_nhdsWithin,ht.eventually (gt_mem_nhds he)] with t hp ht
  intro r
  rw [dist_eq_norm,← ContinuousLinearMap.adjoint_inner_left,
    ← ContinuousLinearMap.star_eq_adjoint,w.adjoint C hp,neg_zero,← inner_sub_left]
  exact ((norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (h r) (norm_nonneg _))).trans_lt ht

theorem uniform_lower (f : Bool → Fin 2 → C.H) (g : ℝ → Bool → Fin 2 → C.H)
    (M : ℝ) (h : ∀ r, quadratic (g r) ≤ M) (μ : Fin 4) :
    TendstoUniformly (fun t r => I * lowerForm f (fun o i => w.step C t 0 (g r o i)) μ)
      (fun r => I * lowerForm f (g r) μ) (𝓝[>] 0) := by
  have hb (o : Bool) (i : Fin 2) (r : ℝ) : ‖g r o i‖ ≤ Real.sqrt M :=
    Real.le_sqrt_of_sq_le ((component_le (g r) o i).trans (h r))
  have hm (j i : Fin 2) : TendstoUniformly
      (fun t r => mixedForm f (fun o k => w.step C t 0 (g r o k)) i j)
      (fun r => mixedForm f (g r) i j) (𝓝[>] 0) :=
    (uniform_inner w (f false i) _ _ (hb false j)).add
      (uniform_inner w (f true j) _ _ (hb true i))
  have ha (j i : Fin 2) := uniform_mul (hm j i) (sigma μ j i / 4)
  simp only [lowerForm,Fin.sum_univ_two]
  exact uniform_mul (((ha 0 0).add (ha 0 1)).add ((ha 1 0).add (ha 1 1))) I

end Gaps
end ChargeLimit.Heat
