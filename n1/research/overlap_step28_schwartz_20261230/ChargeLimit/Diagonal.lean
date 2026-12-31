import ChargeLimit.Weights
import Mathlib.Data.Finset.Prod

/-! Extract *one* rapid scalar from a countable array of rapid tails.
Individual constants and losses can depend on the seminorm. This step
prevents an invalid interchange of a decay order with a seminorm index. -/
noncomputable section
open Filter
namespace ChargeLimit

lemma bound_eventually {u : ℕ → ℝ} {C : ℝ} (h : ∀ᶠ n in atTop, u n ≤ C) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n, u n ≤ B := by
  obtain ⟨m,hm⟩ := eventually_atTop.1 h
  have hn : 0 ≤ ∑ i ∈ Finset.range m, |u i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨|C| + ∑ i ∈ Finset.range m, |u i|,add_nonneg (abs_nonneg _) hn,fun n => ?_⟩
  rcases le_or_gt m n with he | he
  · exact (hm n he).trans ((le_abs_self _).trans (le_add_of_nonneg_right hn))
  · exact (le_abs_self _).trans
      ((Finset.single_le_sum (f:=fun i => |u i|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range.mpr he)).trans (le_add_of_nonneg_left (abs_nonneg _)))

theorem Rapid.diagonal {u : ℕ → ℕ → ℕ → ℝ} (h : ∀ i j, Rapid (u i j)) :
    ∃ b : ℕ → ℝ, (∀ n, 0 < b n) ∧ Rapid b ∧
      ∀ i j, Growth fun n => (b n)⁻¹ * u i j n := by
  classical
  let S (k : ℕ) := (Finset.range (k+1)).product (Finset.range (k+1))
  let P (n k : ℕ) := ∀ ij ∈ S k, length n ^ k * u ij.1 ij.2 n ≤ 1
  have good (k : ℕ) : ∀ᶠ n in atTop, P n k := by
    unfold P
    rw [Filter.eventually_all_finset]
    intro ij _
    obtain ⟨C,_,hc⟩ := h ij.1 ij.2 (k+1)
    filter_upwards [length_top.eventually (eventually_ge_atTop C)] with n hn
    have he := (hc n).trans hn
    rw [pow_succ,mul_right_comm] at he
    exact le_of_mul_le_mul_right (by rw [one_mul]; exact he) (length_pos n)
  let m (n : ℕ) := Nat.findGreatest (P n) n
  let b (n : ℕ) := (length n ^ m n)⁻¹
  have hm (k : ℕ) : ∀ᶠ n in atTop, k ≤ m n ∧ P n (m n) := by
    filter_upwards [good k,eventually_ge_atTop k] with n hn he
    exact ⟨Nat.le_findGreatest he hn,Nat.findGreatest_spec he hn⟩
  refine ⟨b,fun n => inv_pos.mpr (pow_pos (length_pos n) _),fun k => ?_,fun i j => ?_⟩
  · apply bound_eventually (C:=1)
    filter_upwards [hm k] with n hn
    rw [show b n = (length n ^ m n)⁻¹ from rfl,← div_eq_mul_inv,div_le_one (pow_pos (length_pos n) _)]
    exact pow_le_pow_right₀ (length_one n) hn.1
  · -- The diagonal is eventually in every fixed finite square.
    have he : ∀ᶠ n in atTop, (b n)⁻¹ * u i j n ≤ 1 := by
      filter_upwards [hm (max i j)] with n hn
      simp only [b,inv_inv]
      exact hn.2 (i,j) (by simp [S]; omega)
    obtain ⟨B,_,hB⟩ := bound_eventually he
    exact (Growth.const B).mono hB

end ChargeLimit
