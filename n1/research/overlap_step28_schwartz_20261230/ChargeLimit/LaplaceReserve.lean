import ChargeLimit.LaplaceWeight
import ChargeLimit.LaplaceDyadic

/-! A matching lower bound for the full cutoff partition and a comparison at two temperatures. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Laplace

open Haar (Links law)
open Force (chord)
open TreeHaar (Free fill read)
variable {E : Type} [Fintype E] {N : ℕ+} {r R : ℝ} {F G : Links E}

variable {V : GaugeField N} {U : GaugeField (N*2)} {β : ℝ} {c : SU2 → ℝ}

lemma cap_base (F : Links E) {P : Links E → Prop} (h : ∀ᶠ G in 𝓝 F, P G) :
    ∃ δ > 0, ∀ G ∈ cap F δ, P G := by
  have hi : Function.Injective (point (E:=E)) := fun _ _ he =>
    funext fun e => Subtype.ext (congrFun he e)
  have hm := ((point_cont E).isClosedEmbedding hi).isEmbedding.toIsInducing
  rw [hm.nhds_eq_comap F] at h
  exact (nhds_basis_ball.comap point).mem_iff.mp h

lemma cap_mono (F : Links E) {r s : ℝ} (h : r ≤ s) : cap F r ⊆ cap F s :=
  preimage_mono (ball_subset_ball h)

lemma restrict_lower {f : Links E → ℝ} (hf : Integrable f (law E)) (hn : ∀ F, 0 ≤ f F)
    (F : Links E) {b : ℝ} (hr : 0 < r) (h : ∀ G ∈ cap F r, b ≤ f G) :
    volumeAt E r * b ≤ ∫ G, f G ∂law E := by
  have hm := cap_measurable F r
  have he : (cap F r).indicator (fun _ => b) ≤ f := by
    intro G
    by_cases hg : G ∈ cap F r
    · rw [indicator_of_mem hg]
      exact h G hg
    rw [indicator_of_notMem hg]
    exact hn G
  have hi := integral_mono ((integrable_const _).indicator hm) hf he
  rw [integral_indicator_const _ hm,smul_eq_mul,measureReal_def,mass F hr] at hi
  exact hi

def allowance (c : SU2 → ℝ) (N : ℕ+) :=
  prefactor c (1 : GaugeField N) 1 / 2 * Real.exp (-price N)

lemma allowance_pos (hc : IsCutoff c) (N : ℕ+) : 0 < allowance c N :=
  mul_pos (half_pos (pre_pos hc N)) (Real.exp_pos _)

theorem reserve (hc : IsCutoff c) (N : ℕ+) :
    ∃ δ > 0, ∀ r : ℝ, 0 < r → r ≤ δ → ∀ β : ℝ, 0 < β → β*r^2 = 1 →
      volumeAt (Free N) r * allowance c N ≤ partition β c (1 : GaugeField N) := by
  obtain ⟨δ,hδ,h⟩ := cap_base 1 ((pre_cont hc (1 : GaugeField N)).continuousAt.eventually
    (lt_mem_nhds (half_lt_self (pre_pos hc N))))
  refine ⟨δ,hδ,fun r hr hle β hb hs => restrict_lower (int_ok β hc 1) (int_nn β hc 1)
    1 hr (fun F hF => ?_)⟩
  refine mul_le_mul (h F (cap_mono 1 hle hF)).le ?_ (Real.exp_pos _).le (pre_nn hc _ _)
  rw [Real.exp_le_exp,neg_mul,neg_le_neg_iff]
  exact (mul_le_mul_of_nonneg_left (upper hr hF) hb.le).trans_eq (by rw [mul_left_comm,hs,mul_one])

end ChargeLimit.Laplace
