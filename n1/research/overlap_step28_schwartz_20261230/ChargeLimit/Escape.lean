import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Sequences

/-! Compactness modulo directions which do not affect the data.
No a priori bound on any coordinate of the fitting sequence. -/
noncomputable section
open Filter Metric
open scoped Topology
namespace ChargeLimit
namespace Escape

variable {d : ℕ} {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {F : (Fin d → ℂ) → Y} {g : Y}

def scale (x : Fin d → ℂ) : ℝ := ‖x‖⁻¹

def unit (x : Fin d → ℂ) : Fin d → ℂ := scale x • x

lemma unit_limit {x : ℕ → (Fin d → ℂ)} (hx : Tendsto (fun n => ‖x n‖) atTop atTop) :
    ∃ u : Fin d → ℂ, u ≠ 0 ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n => unit (x (φ n))) atTop (𝓝 u) := by
  have hf : ∃ᶠ n in atTop, unit (x n) ∈ sphere (0 : Fin d → ℂ) 1 := by
    apply Eventually.frequently
    filter_upwards [hx.eventually (eventually_gt_atTop 0)] with n hn
    rw [mem_sphere_zero_iff_norm,unit,scale,norm_smul,Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ hn.ne']
  obtain ⟨u,hu,φ,hφ,ht⟩ := (isCompact_sphere _ _).tendsto_subseq' (x:=fun n => unit (x n)) hf
  exact ⟨u,fun h => by simp [h] at hu,φ,hφ,ht⟩

lemma bounded_case {x : ℕ → (Fin d → ℂ)}
    (hx : ¬ Tendsto (fun n => ‖x n‖) atTop atTop)
    (hc : Continuous F) (ht : Tendsto (F ∘ x) atTop (𝓝 g)) :
    ∃ u, F u = g := by
  rw [Filter.tendsto_atTop] at hx
  obtain ⟨b,hb⟩ := not_forall.mp hx
  have hf : ∃ᶠ n in atTop, x n ∈ closedBall (0 : Fin d → ℂ) b := by
    intro he
    apply hb
    filter_upwards [he] with n hn
    rw [mem_closedBall_zero_iff,not_le] at hn
    exact hn.le
  obtain ⟨u,_,φ,hφ,hu⟩ := (isCompact_closedBall _ _).tendsto_subseq' hf
  exact ⟨u,tendsto_nhds_unique (hc.continuousAt.tendsto.comp hu)
    (ht.comp hφ.tendsto_atTop)⟩

/-- Every limiting direction of an escaping sequence is invisible to
the data, even after arbitrary complex multiples are added to a point. -/
def Inactive (F : (Fin d → ℂ) → Y) (g : Y) : Prop :=
  ∀ (x : ℕ → (Fin d → ℂ)) (u : Fin d → ℂ), Tendsto (F ∘ x) atTop (𝓝 g) →
    Tendsto (fun n => ‖x n‖) atTop atTop → Tendsto (unit ∘ x) atTop (𝓝 u) →
      ∀ (a : Fin d → ℂ) (c : ℂ), F (a + c • u) = F a

private theorem eliminate (hc : Continuous F) (hi : Inactive F g)
    (s : Finset (Fin d)) (x : ℕ → (Fin d → ℂ))
    (hs : ∀ n i, i ∉ s → x n i = 0) (ht : Tendsto (F ∘ x) atTop (𝓝 g)) :
    ∃ u, F u = g := by
  induction s using Finset.strongInductionOn generalizing x with
  | _ s ih =>
    by_cases ha : Tendsto (fun n => ‖x n‖) atTop atTop
    · obtain ⟨u,hu,φ,hφ,hdir⟩ := unit_limit ha
      have he := hi (x ∘ φ) u (ht.comp hφ.tendsto_atTop) (ha.comp hφ.tendsto_atTop) hdir
      have hz (i : Fin d) (h : i ∉ s) : u i = 0 := by
        have hk := (continuous_apply i).continuousAt.tendsto.comp hdir
        apply tendsto_nhds_unique hk
        simp only [Function.comp_def,unit,Pi.smul_apply,hs _ i h,smul_zero]
        exact tendsto_const_nhds
      obtain ⟨i,hi⟩ : ∃ i, u i ≠ 0 := by
        by_contra! h
        exact hu (funext h)
      have his : i ∈ s := by by_contra h; exact hi (hz i h)
      refine ih (s.erase i) (Finset.erase_ssubset his)
        (fun n => x n + (-(x n i / u i)) • u) ?_ ?_
      · intro n j hj
        simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
        by_cases h : j = i
        · rw [h,neg_mul,div_mul_cancel₀ _ hi,add_neg_cancel]
        · have hjs : j ∉ s := fun hjs => hj (Finset.mem_erase.mpr ⟨h,hjs⟩)
          rw [hs n j hjs,hz j hjs,mul_zero,zero_add]
      · simpa only [Function.comp_def,he] using ht
    · exact bounded_case ha hc ht

theorem attain (hc : Continuous F) (hi : Inactive F g)
    {x : ℕ → (Fin d → ℂ)} (ht : Tendsto (F ∘ x) atTop (𝓝 g)) : ∃ u, F u = g :=
  eliminate hc hi Finset.univ x (by simp) ht

end Escape
end ChargeLimit
