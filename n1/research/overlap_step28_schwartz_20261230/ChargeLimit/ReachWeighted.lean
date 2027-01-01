import ChargeLimit.ReachDecay

/-! All polynomial row moments, also along arbitrary embedded families of links. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.LocalResponse

open Chart (Near Index Bounds)
variable {N : ℕ+} {c : SU2 → ℝ} {n d : ℕ} {x y z : Index N} {p q r : ℝ}
open Haar (Edge straight)
open Chart (seed unit encode)
open FreeHessian (I idx inverse)
variable {D M K : ℝ}
open Force (Face faces visits)
open FreeHessian (touched stars active member readL firstTerm localH probe Bound ray)
variable {i j k : I N} {f : Face N} {X Y Z : Chart.Field N}
variable {a b : Coarse N}
open Chart (hessian action)
open Fluctuation (gaugeForm)

variable {E : Type} [Fintype E]

lemma Decay.moment (h : Decay c p M) (hp : 0 < p) (ht : p < 1) (hm : 0 ≤ M)
    (k : ℕ) (a : Coarse N) (e : E ↪ Coarse N) :
    ∑ i, (steps (cross N a) (cross N (e i)):ℝ)^k * |kernel c a (e i)| ≤ M * total p k := by
  let j := e.trans (cross N)
  have he := mul_le_mul_of_nonneg_left (moments hp.le ht k (cross N a) j) hm
  rw [Finset.mul_sum] at he
  apply le_trans _ he
  apply Finset.sum_le_sum
  intro i _
  rw [mul_left_comm M]
  exact mul_le_mul_of_nonneg_left (h _ _) (by positivity)

theorem weighted (hc : IsCutoff c) (k : ℕ) :
    ∃ W : ℝ, 0 < W ∧ ∀ {N : ℕ+} (a : Coarse N) {E : Type} [Fintype E] (e : E ↪ Coarse N),
      ∑ i, (steps (cross N a) (cross N (e i)):ℝ)^k * |kernel c a (e i)| ≤ W := by
  obtain ⟨p,M,hp,ht,hm,h⟩ := decay hc
  have hh := total_nonneg hp.le k
  refine ⟨1 + M * total p k,by positivity,?_⟩
  intro N a E _ e
  exact (h.moment hp ht hm.le k a e).trans (le_add_of_nonneg_left zero_le_one)

theorem row_sum (hc : IsCutoff c) :
    ∃ W : ℝ, 0 < W ∧ ∀ {N : ℕ+} (a : Coarse N), ∑ b, |kernel c a b| ≤ W := by
  obtain ⟨W,hw,h⟩ := weighted hc 0
  exact ⟨W,hw,fun a => by simpa using h a (Function.Embedding.refl _)⟩

end ChargeLimit.LocalResponse
