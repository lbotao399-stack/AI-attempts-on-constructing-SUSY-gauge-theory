import ChargeLimit.HeatBootstrap

/-! Norm convergence to the point row. We retain a bound on the
error at every positive radius for later spatial integrations. -/
noncomputable section
open Paper MeasureTheory Filter Set
open scoped Topology SchwartzMap
namespace ChargeLimit.Heat

variable {E : Type*} [NormedAddCommGroup E] {B : ℝ → ℝ → E}
  {e r s C : ℝ} {N J : ℕ}

lemma eventually_scale : ∀ᶠ r in 𝓝[>] (0:ℝ), Scale r :=
  (show ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r from self_mem_nhdsWithin).and
    (nhdsWithin_le_nhds (ge_mem_nhds zero_lt_one))

def error (N J : ℕ) (C e r : ℝ) :=
  8*r/e * (2 * cost N J C * (e/2)⁻¹ ^ (N+J))

lemma error_zero (N J : ℕ) (C e : ℝ) :
    Tendsto (error N J C e) (𝓝[>] 0) (𝓝 0) := by
  have hc : Continuous (error N J C e) := by unfold error; fun_prop
  simpa [error] using (hc.tendsto 0).mono_left
    (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))

namespace SmearEstimate
variable (h : SmearEstimate B N J C)
include h

lemma dist_bound (he : Scale e) (hr : Scale r) (hs : Scale s) :
    dist (B e r) (B e s) ≤ error N J C e s + error N J C e r := by
  have ha := he.1
  have hb := hr.1
  have hc := hs.1
  exact (h.compare e r s he hr hs).trans (add_le_add
    (mul_le_mul_of_nonneg_left (h.uniform he.half hr) (by positivity))
    (mul_le_mul_of_nonneg_left (h.uniform he.half hs) (by positivity)))

theorem point_exists [CompleteSpace E] (he : Scale e) :
    ∃ A, Tendsto (B e) (𝓝[>] 0) (𝓝 A) := by
  apply cauchy_map_iff_exists_tendsto.mp
  refine Metric.cauchy_iff.mpr ⟨inferInstance,fun ε hε => ?_⟩
  let S := {r | Scale r ∧ error N J C e r < ε/2}
  have ht : S ∈ 𝓝[>] 0 :=
    eventually_scale.and ((error_zero N J C e).eventually (gt_mem_nhds (half_pos hε)))
  refine ⟨B e '' S,image_mem_map ht,?_⟩
  rintro _ ⟨r,hr,rfl⟩ _ ⟨s,hs,rfl⟩
  exact (h.dist_bound he hr.1 hs.1).trans_lt
    ((add_lt_add hs.2 hr.2).trans_eq (add_halves ε))

theorem point_bound {A : E} (he : Scale e) (ht : Tendsto (B e) (𝓝[>] 0) (𝓝 A)) :
    ‖A‖ ≤ 2 * cost N J C * e⁻¹ ^ (N+J) :=
  le_of_tendsto ht.norm (eventually_scale.mono fun _ hr => h.uniform he hr)

theorem point_error {A : E} (he : Scale e) (ht : Tendsto (B e) (𝓝[>] 0) (𝓝 A))
    (hr : Scale r) : dist (B e r) A ≤ error N J C e r := by
  have hl := (error_zero N J C e).add_const (error N J C e r)
  rw [zero_add] at hl
  exact le_of_tendsto_of_tendsto (tendsto_const_nhds.dist ht) hl
    (eventually_scale.mono fun _ hs => h.dist_bound he hr hs)

end SmearEstimate
end ChargeLimit.Heat
