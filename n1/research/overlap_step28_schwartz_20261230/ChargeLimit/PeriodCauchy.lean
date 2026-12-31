import ChargeLimit.PeriodPlane

/-! Convergence everywhere from convergence on the list of
Euclidean probes, using only eventual two-plane positivity. -/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology
namespace ChargeLimit.Heat.Period
open VacuumSign
open scoped InnerProductSpace
variable {D : Type} [AddCommGroup D] [Module ℂ D]
variable {G : Entries D} {M : ℕ → Entries D} {r : ℕ → D} {i : ℕ → ℕ}

def Stable (M : ℕ → Entries D) := ∀ x y, CauchySeq (fun n => M n x y)

lemma cauchy_of_approx {f : ℕ → ℂ} (h : ∀ ε : ℝ, 0 < ε →
    ∃ g : ℕ → ℂ, CauchySeq g ∧ ∀ᶠ n in atTop, dist (f n) (g n) < ε) :
    CauchySeq f := by
  refine Metric.cauchySeq_iff.mpr fun ε he => ?_
  have he' : 0 < ε / 3 := by positivity
  obtain ⟨g,hg,hu⟩ := h _ he'
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hg _ he'
  obtain ⟨K,hK⟩ := eventually_atTop.mp hu
  refine ⟨max K N,fun m hm n hn => ?_⟩
  have h1 := hK m (le_of_max_le_left hm)
  have h2 := hK n (le_of_max_le_left hn)
  have h3 := hN m (le_of_max_le_right hm) n (le_of_max_le_right hn)
  rw [dist_comm] at h2
  exact (dist_triangle4 _ (g m) (g n) _).trans_lt (by linarith)

namespace GramTest
variable (h : GramTest M r)
include h

theorem stable (a : ∀ k l, CauchySeq (fun n => M n (r k) (r l))) : Stable M := by
  have left (k : ℕ) (y : D) : CauchySeq (fun n => M n (r k) y) := by
    refine cauchy_of_approx fun ε he => ?_
    obtain ⟨R,hp,hR⟩ := h.upper (r k)
    obtain ⟨l,hl⟩ := h.dense y (ε/R) (by positivity)
    refine ⟨_,a k l,?_⟩
    filter_upwards [hl,hR,h.positive (r k) (y-r l)] with n hn hr hg
    rw [dist_eq_norm,← map_sub]
    refine (plane_bound hg).trans_lt ?_
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left hr (Real.sqrt_nonneg _)).trans_lt
      ((lt_div_iff₀ hp).mp hn)
  intro x y
  refine cauchy_of_approx fun ε he => ?_
  obtain ⟨R,hp,hR⟩ := h.upper y
  obtain ⟨k,hk⟩ := h.dense x (ε/R) (by positivity)
  refine ⟨_,left k y,?_⟩
  filter_upwards [hk,hR,h.positive (x-r k) y] with n hn hr hg
  rw [dist_eq_norm,← LinearMap.sub_apply,← map_sub]
  exact (plane_bound hg).trans_lt ((mul_le_mul_of_nonneg_left hr
    (Real.sqrt_nonneg _)).trans_lt ((lt_div_iff₀ hp).mp hn))

theorem extract : ∃ i : ℕ → ℕ, StrictMono i ∧ Stable (M ∘ i) := by
  let F (p : ℕ × ℕ) (n : ℕ) := M n (r p.1) (r p.2)
  obtain ⟨j,hj,ht⟩ := bounded_list (F := F) (fun _ => h.limited _ _)
  exact ⟨j,hj,(h.further hj).stable fun k l => ht (k,l)⟩

end GramTest
end ChargeLimit.Heat.Period
