import ChargeLimit.Periodic.Growth

/-! Control the normalization correction for all twelve transverse choices with one constant. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop.WindowBound

open Matrix
open Screening (mesh mesh_pos)
open RealWave (energy waves)
open Probe (faceCap)
variable {N : ℕ+} {h m n K L r t : ℝ} {i j : Fin 4} {c : Root} {s : Bool}

lemma uniform_growth (hm : 0 < m) : ∃ M : ℝ, 0 < M ∧ ∀ (N : ℕ+) {i j : Fin 4}, i ≠ j →
    |Holonomy.gauge N i j m| ≤ M * N.val ∧ |Holonomy.combined N i j m| ≤ M * N.val := by
  let D := {p : Fin 4 × Fin 4 // p.1 ≠ p.2}
  choose C _ h using fun x : D => pair_growth x.2 hm
  obtain ⟨M,hM⟩ := Finite.bddAbove_range C
  refine ⟨max 1 M,lt_max_of_lt_left zero_lt_one,?_⟩
  intro N i j e
  let x : D := ⟨(i,j),e⟩
  have ha : C x ≤ max 1 M := (hM (mem_range_self x)).trans (le_max_right _ _)
  have hb := mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ (N.val:ℝ))
  exact ⟨(h x N).1.trans hb,(h x N).2.trans hb⟩

lemma loss_le {M : ℝ} (t K : ℝ) (hm : 0 < M) (hl : |L| ≤ M * N.val) :
    loss N t K L ≤ 2*(K+M/8) * (|t| * (N.val:ℝ)^3)^2 := by
  have hh : |L| ≤ M * (N.val:ℝ)^6 :=
    hl.trans (mul_le_mul_of_nonneg_left (le_self_pow₀ (period_ge N) (by decide)) hm.le)
  have he := mul_le_mul (fraction_le N t) hh (abs_nonneg _) (by positivity)
  refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl he)
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  rw [mul_pow (|t|),sq_abs]
  ring

end ChargeLimit.VectorLoop.WindowBound
