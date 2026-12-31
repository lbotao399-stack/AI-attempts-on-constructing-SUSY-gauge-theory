import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A common momentum cut makes the finite sum telescope before any estimate is taken. OA Running witness (4). -/

noncomputable section

open Filter Topology Set Function

namespace MarkedProduct

theorem rescale {L : ℝ} (h : 0 < L) :
    Tendsto (fun d : ℝ => L*d) (𝓝[>] 0) (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_,?_⟩
  · simpa only [mul_zero] using ((tendsto_id.const_mul L : Tendsto (fun d : ℝ => L*d) (𝓝 0) (𝓝 (L*0))).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ))))
  · filter_upwards [self_mem_nhdsWithin] with d hd
    exact mul_pos h hd

variable {J : ℕ → ℝ → ℝ} {u : ℕ → ℝ} {L κ C : ℝ} {q : ℕ}

def Difference (J : ℕ → ℝ → ℝ) (u : ℕ → ℝ) (L : ℝ) (q : ℕ) : Prop :=
  ∀ j < q, Tendsto (fun d => J (j+1) d - J j (L*d)) (𝓝[>] (0:ℝ)) (𝓝 (u j))

theorem common_cut (h : 0 < L) (v : Difference J u L q) :
    Tendsto (fun d => J q d - J 0 (L^q*d)) (𝓝[>] (0:ℝ))
      (𝓝 (∑ j ∈ Finset.range q, u j)) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Finset.sum_range_succ, add_comm _ (u q)]
    have t := (v q (Nat.lt_succ_self q)).add
      ((ih (fun j p => v j (Nat.lt_succ_of_lt p))).comp (rescale h))
    apply t.congr'
    refine Eventually.of_forall fun d => ?_
    simp only [comp_apply,pow_succ,mul_assoc]
    ring

theorem bounded_center (h : 0 < L) (v : Difference J u L q)
    (p : ∀ j ≤ q, ∀ᶠ d in 𝓝[>] (0:ℝ), |J j d - κ * Real.log (1/d)| ≤ C) :
    |∑ j ∈ Finset.range q, (u j - κ * Real.log L)| ≤ 2*C := by
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  apply le_of_tendsto (((common_cut h v).sub_const ((q:ℝ) * (κ * Real.log L))).abs)
  filter_upwards [p q le_rfl, (rescale (pow_pos h q)).eventually (p 0 (Nat.zero_le _)),
    self_mem_nhdsWithin] with d t r hd
  change 0 < d at hd
  rw [Real.log_div one_ne_zero (mul_pos (pow_pos h q) hd).ne', Real.log_one,
    Real.log_mul (pow_pos h q).ne' hd.ne',Real.log_pow] at r
  rw [Real.log_div one_ne_zero hd.ne',Real.log_one] at t
  rw [abs_le] at r t ⊢
  constructor <;> linarith only [r.1,r.2,t.1,t.2]

end MarkedProduct

#print axioms MarkedProduct.rescale
#print axioms MarkedProduct.common_cut
#print axioms MarkedProduct.bounded_center
