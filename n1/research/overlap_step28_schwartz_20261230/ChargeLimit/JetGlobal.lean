import ChargeLimit.JetLocal
import ChargeLimit.JetRegular

/-! Uniform extension of the quadratic jet estimate to the entire fiber. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.ThermalJet

open Haar (Links law Edge)
open TreeHaar (Free fill)
open Force (chord)
open Chart.Coordinates (distance)
variable {E : Type} [Fintype E] {N : ℕ+} {β r R s κ : ℝ} {c : SU2 → ℝ}

open LocalHaar (Space put get)
open Chart (diag hessian)
variable {x : Links E} {u : Space E} {A q : Links E → ℝ} {a t M : ℝ}

open scoped ContDiff
open Chart (line first second hessian)
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {f : ℝ × X → ℝ} {p : ℝ × X} {n : ℕ}

open LocalHaar (Env entry)
open Asymptotic (size dim)
variable {F Q : ℝ × Links E → ℝ}

lemma Regular.smooth (h : Regular F) : ContDiffAt ℝ ∞ (chart F) 0 := by
  obtain ⟨f,hf,rfl⟩ := h
  let g (u : LocalHaar.Space E) := entry (put u)
  have hg : ContDiff ℝ ∞ g := contDiff_pi.mpr fun i =>
    (Chart.Bounds.links_all ∞).comp (contDiff_apply ℝ _ i)
  have h0 : ContDiffAt ℝ ∞ f ((0:ℝ),g 0) := by
    unfold g
    rw [LocalHaar.put_zero]
    exact hf 1
  exact h0.comp (f:=fun p : ℝ × LocalHaar.Space E => (p.1,g p.2)) 0
    (contDiff_fst.prodMk (hg.comp contDiff_snd)).contDiffAt

lemma Regular.global (h : Regular F) (hs : Flat (chart F)) (n : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ t : ℝ in 𝓝 0, ∀ x, |jet F n (t,x)| ≤ B * Gibbs.distSq x 1 := by
  obtain ⟨K,hk,he⟩ := h.bound n
  obtain ⟨M,hm,hl⟩ := near h.smooth hs n
  obtain ⟨δ,hd,hb⟩ := Metric.mem_nhds_iff.mp hl
  refine ⟨M + K/δ^2,by positivity,?_⟩
  filter_upwards [he,ball_mem_nhds (0:ℝ) hd] with t ht ha
  intro x
  rw [add_mul]
  have hg := Gibbs.dist_nonneg x 1
  by_cases hx : dist x 1 < δ
  · have hm' : (t,x) ∈ ball ((0:ℝ),1) δ := by
      rw [mem_ball,Prod.dist_eq]
      exact max_lt ha hx
    exact (hb hm').trans (le_add_of_nonneg_right (by positivity))
  apply (ht x).trans
  apply le_add_of_nonneg_of_le (by positivity)
  have hh := (pow_le_pow_left₀ hd.le (not_lt.mp hx) 2).trans (Asymptotic.metric_bound x)
  calc
    K = K/δ^2 * δ^2 := (div_mul_cancel₀ _ (by positivity)).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hh (by positivity)

end ChargeLimit.ThermalJet
