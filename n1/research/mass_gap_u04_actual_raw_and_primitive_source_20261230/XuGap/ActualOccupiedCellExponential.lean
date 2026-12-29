import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Complex.Exponential
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Int.Order.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
noncomputable section
open scoped BigOperators
namespace XuGap

/-- Every finite set of actual lifted integer coordinates has the same
uniform exponential mass; repetitions of a periodic representative are
not independent additional labels in this bound. -/
theorem actualOccupiedIntExpMass (s : Finset ℤ) (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) :
    (∑ z ∈ s, Real.exp (-t*(z.natAbs:ℝ))) ≤ 4/t := by
  have hr : Real.exp (-t) < 1 := by
    rw [←Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by linarith)
  have hn : 0 ≤ Real.exp (-t) := (Real.exp_pos _).le
  have hg := summable_geometric_of_lt_one hn hr
  have hden : t/2 ≤ 1-Real.exp (-t) := by
    have h := Real.add_one_le_exp t
    have hinv : Real.exp (-t) ≤ 1/(1+t) := by
      rw [Real.exp_neg,one_div]
      exact (inv_le_inv₀ (Real.exp_pos _) (by linarith : 0<1+t)).mpr (by linarith)
    have hh : t/2 ≤ 1-1/(1+t) := by
      have hpos : 0 < 1+t := by linarith
      have he : 1-1/(1+t) = t/(1+t) := by field_simp
      rw [he]
      apply (le_div_iff₀ hpos).mpr
      nlinarith [mul_nonneg ht.le (sub_nonneg.mpr ht1)]
    linarith
  have hb (k : ℕ) : (s.filter (fun z => z.natAbs=k)).card ≤ 2 := by
    have hs : s.filter (fun z => z.natAbs=k) ⊆ { (k:ℤ), -(k:ℤ) } := by
      intro z hz
      exact by simpa only [Finset.mem_insert,Finset.mem_singleton] using
        (Int.natAbs_eq_iff.mp (Finset.mem_filter.mp hz).2)
    exact (Finset.card_le_card hs).trans (Finset.card_insert_le _ _)
  calc
    _ = ∑ k ∈ s.image Int.natAbs, ∑ z ∈ s with z.natAbs=k,
        Real.exp (-t*(z.natAbs:ℝ)) := by
      symm
      exact Finset.sum_fiberwise_of_maps_to (fun z hz => Finset.mem_image_of_mem _ hz) _
    _ ≤ ∑ k ∈ s.image Int.natAbs, 2 * (Real.exp (-t))^k := by
      apply Finset.sum_le_sum
      intro k _
      calc
        _ = ((s.filter (fun z => z.natAbs=k)).card:ℝ)* (Real.exp (-t))^k := by
          rw [←nsmul_eq_mul,←Finset.sum_const]
          apply Finset.sum_congr rfl
          intro z hz
          rw [(Finset.mem_filter.mp hz).2,mul_comm (-t),Real.exp_nat_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hb k) (pow_nonneg hn _)
    _ ≤ 2*(∑' k : ℕ, (Real.exp (-t))^k) := by
      rw [←Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hg.sum_le_tsum _ (fun _ _ => pow_nonneg hn _)) (by norm_num)
    _ = 2*(1-Real.exp (-t))⁻¹ := by rw [tsum_geometric_of_lt_one hn hr]
    _ ≤ 4/t := by
      rw [show (4:ℝ)/t=2*(t/2)⁻¹ by field_simp; ring]
      exact mul_le_mul_of_nonneg_left ((inv_le_inv₀ (by linarith [hr]) (by positivity)).mpr hden) (by norm_num)

#print axioms actualOccupiedIntExpMass
end XuGap
