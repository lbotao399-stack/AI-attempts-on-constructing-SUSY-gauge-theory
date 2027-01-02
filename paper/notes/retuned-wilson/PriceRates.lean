import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Comparison at ratio 1/4 for branches with a common anchor

The interaction estimate goes backwards. The coupling error starts
at zero and accumulates in the opposite direction.
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 24000
set_option maxRecDepth 7000
noncomputable section
namespace Paper.Occupied
open Finset

/-- After multiplication by 4^(k-i), use 3 R - B to telescope. -/
theorem price_quarter_sum (k : ℕ) (R B a : ℕ → ℝ)
    (h0 : B 0 = 0) (hr : 0 ≤ R 0) (hb : ∀ i ≤ k, 0 ≤ B i)
    (ha : ∀ i < k, 0 ≤ a i) (hs : ∑ i ∈ range k, a i ≤ 1/4)
    (hR : ∀ i < k, R i = R (i+1) + B (i+1))
    (hB : ∀ i < k, B (i+1) ≤ B i / 4 + a i * R i) :
    (3 - 4 * ∑ i ∈ range k, a i) * R 0 + B k ≤ 3 * R k ∧
      ∀ i ≤ k, R i + B i ≤ 3/2 * R k := by
  have hle (i : ℕ) (hi : i ≤ k) : R i + B i ≤ R 0 := by
    induction i with
    | zero => simp [h0]
    | succ j ih =>
      rw [← hR j hi]
      exact (le_add_of_nonneg_right (hb j (by omega))).trans (ih (by omega))
  have hpot (i : ℕ) (hi : i ≤ k) :
      (3 - 4 * ∑ j ∈ range i, a j) * R 0 + B i ≤ 3 * R i := by
    induction i with
    | zero => simp [h0]
    | succ j ih =>
      have hj : R j ≤ R 0 :=
        (le_add_of_nonneg_right (hb j (by omega))).trans (hle j (by omega))
      rw [sum_range_succ]
      linarith only [ih (by omega),hR j hi,hB j hi,
        mul_le_mul_of_nonneg_left hj (ha j hi)]
  have hend := hpot k le_rfl
  refine ⟨hend,fun i hi => (hle i hi).trans ?_⟩
  linarith only [hend,hb k le_rfl,mul_le_mul_of_nonneg_right hs hr]

def priceTail (k : ℕ) (p : ℕ → ℝ) (t : ℝ) (i : ℕ) : ℝ :=
  if _ : i < k then (priceTail k p t (i+1) + p (i+1))/4 else t
termination_by k-i

theorem priceTail_step {k i : ℕ} {p : ℕ → ℝ} {t : ℝ} (hi : i < k) :
    priceTail k p t i = (priceTail k p t (i+1) + p (i+1))/4 := by
  rw [priceTail.eq_1,dif_pos hi]

theorem priceTail_top (k : ℕ) (p : ℕ → ℝ) (t : ℝ) : priceTail k p t k = t := by
  rw [priceTail.eq_1,dif_neg (lt_irrefl _)]

theorem priceTail_nonneg {k : ℕ} {p : ℕ → ℝ} {t : ℝ}
    (hp : ∀ i, 0 ≤ p i) (ht : 0 ≤ t) (i : ℕ) (hi : i ≤ k) : 0 ≤ priceTail k p t i := by
  refine Nat.decreasingInduction (motive:=fun j _ => 0 ≤ priceTail k p t j) ?_ ?_ hi
  · intro j hj ih
    rw [priceTail_step hj]
    exact div_nonneg (add_nonneg ih (hp _)) (by norm_num)
  · rwa [priceTail_top]

theorem price_quarter_scale (k : ℕ) (p a : ℕ → ℝ) {t : ℝ}
    (hp : ∀ i, 0 ≤ p i) (ht : 0 ≤ t) (h0 : p 0 = 0)
    (ha : ∀ i < k, 0 ≤ a i) (hs : ∑ i ∈ range k, a i ≤ 1/4)
    (hstep : ∀ i < k, p (i+1) ≤ p i +
      a i * (priceTail k p t (i+1) + p (i+1))) :
    ∀ i ≤ k, 4^(k-i) * (priceTail k p t i + p i) ≤ 3/2 * t := by
  let R (i : ℕ) := 4^(k-i) * priceTail k p t i
  let B (i : ℕ) := 4^(k-i) * p i
  have he (i : ℕ) (hi : i < k) :
      (4:ℝ)^(k-i) = 4^(k-(i+1))*4 := by
    rw [← pow_succ,show k-(i+1)+1 = k-i by omega]
  have hR (i : ℕ) (hi : i < k) : R i = R (i+1) + B (i+1) := by
    dsimp only [R,B]
    rw [he i hi,priceTail_step hi]
    ring
  have hB (i : ℕ) (hi : i < k) : B (i+1) ≤ B i / 4 + a i * R i := by
    dsimp only [B,R]
    rw [he i hi,priceTail_step hi]
    exact (mul_le_mul_of_nonneg_left (hstep i hi)
      (show (0:ℝ) ≤ 4^(k-(i+1)) by positivity)).trans_eq (by ring)
  have H := (price_quarter_sum k R B a (by simp [B,h0])
    (show 0 ≤ R 0 from mul_nonneg (pow_nonneg (by norm_num : (0:ℝ) ≤ 4) _)
      (priceTail_nonneg hp ht 0 (Nat.zero_le k)))
    (fun i _ => mul_nonneg (pow_nonneg (by norm_num : (0:ℝ) ≤ 4) _) (hp i)) ha hs hR hB).2
  intro i hi
  rw [mul_add]
  have h := H i hi
  have htop : R k = t := by simp [R,priceTail_top]
  rw [htop] at h
  exact h

theorem price_ratio_error {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {z z' : ℂ} {u u' : E} {a ε M : ℝ} (hz : z ≠ 0) (ha : 0 < a) (hs : a ≤ ‖z'‖)
    (hF : ‖u - u'‖ ≤ ε) (he : ‖z - z'‖ ≤ ε) (hm : ‖z⁻¹ • u‖ ≤ M) :
    ‖z⁻¹ • u - z'⁻¹ • u'‖ ≤ ε * (1 + M) / a := by
  have hz' : z' ≠ 0 := norm_pos_iff.mp (ha.trans_le hs)
  have hv : z' • (z⁻¹ • u - z'⁻¹ • u') = (u-u') - (z-z') • (z⁻¹ • u) := by
    rw [smul_sub,sub_smul]
    simp only [smul_smul,mul_inv_cancel₀ hz,mul_inv_cancel₀ hz',one_smul]
    abel
  rw [le_div_iff₀ ha,mul_comm]
  refine (mul_le_mul_of_nonneg_right hs (norm_nonneg _)).trans ?_
  rw [← norm_smul,hv]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul,mul_add,mul_one]
  exact add_le_add hF (mul_le_mul he hm (norm_nonneg _) ((norm_nonneg _).trans he))

/-- A perturbation in step i enters exactly k-i subsequent readings. -/
theorem price_triangle (δ A : ℕ → ℝ) (h0 : δ 0 = 0) (k : ℕ)
    (hd : ∀ i < k, |δ (i+1) - δ i| ≤ A i) :
    (∑ i ∈ range (k+1), |δ i|) ≤ ∑ i ∈ range k, ((k-i : ℕ) : ℝ) * A i := by
  suffices h : |δ k| ≤ (∑ i ∈ range k, A i) ∧
      (∑ i ∈ range (k+1), |δ i|) ≤ ∑ i ∈ range k, ((k-i : ℕ) : ℝ) * A i from h.2
  revert hd
  induction k with
  | zero =>
    intro _
    simp [h0]
  | succ k ih =>
    intro hd
    obtain ⟨hp,ht⟩ := ih (fun i hi => hd i (by omega))
    have hb : |δ (k+1)| ≤ ∑ i ∈ range (k+1), A i := by
      rw [sum_range_succ]
      calc
        _ = |δ k + (δ (k+1) - δ k)| := by rw [add_comm (δ k),sub_add_cancel]
        _ ≤ |δ k| + |δ (k+1) - δ k| := abs_add_le _ _
        _ ≤ _ := add_le_add hp (hd k (by omega))
    refine ⟨hb,?_⟩
    calc
      _ = (∑ i ∈ range (k+1), |δ i|) + |δ (k+1)| := sum_range_succ _ _
      _ ≤ (∑ i ∈ range k, ((k-i : ℕ) : ℝ) * A i) +
            ∑ i ∈ range (k+1), A i := add_le_add ht hb
      _ = ∑ i ∈ range (k+1), ((k+1-i : ℕ) : ℝ) * A i := by
        rw [sum_range_succ A,← add_assoc,← sum_add_distrib,
          sum_range_succ (fun i => ((k+1-i : ℕ) : ℝ) * A i)]
        rw [show k+1-k = 1 by omega,Nat.cast_one,one_mul]
        refine congrArg (fun x : ℝ => x + A k) (sum_congr rfl ?_)
        intro i hi
        have hik := mem_range.mp hi
        rw [show k+1-i = (k-i)+1 by omega,Nat.cast_add,Nat.cast_one,add_mul,one_mul]

open Filter Topology

theorem price_convolution {D : ℕ → ℝ} (h : Tendsto D atTop (𝓝 0)) :
    Tendsto (fun k : ℕ => ∑ i ∈ range k,
      ((k-i : ℕ) : ℝ) * (1/4 : ℝ)^(k-1-i) * D i) atTop (𝓝 0) := by
  obtain ⟨C,hC,hb⟩ := h.cauchySeq.isBounded_range.exists_pos_norm_le
  let A := fun j : ℕ => ((j+1 : ℕ) : ℝ) * (1/4 : ℝ)^j
  have ha : Summable A := by
    simpa only [A,Nat.choose_one_right] using
      summable_choose_mul_geometric_of_norm_lt_one 1
        (r := (1/4 : ℝ)) (by norm_num [Real.norm_eq_abs])
  let F := fun k j : ℕ => if j < k then A j * D (k-1-j) else 0
  have hp (j : ℕ) : Tendsto (fun k => F k j) atTop (𝓝 0) := by
    have ht : Tendsto (fun k : ℕ => k-1-j) atTop atTop := by
      refine tendsto_atTop.2 fun n => ?_
      filter_upwards [eventually_ge_atTop (n+j+1)] with k hk
      omega
    have hh := (h.comp ht).const_mul (A j)
    rw [mul_zero] at hh
    refine hh.congr' ?_
    filter_upwards [eventually_gt_atTop j] with k hk
    simp only [F,if_pos hk,Function.comp_apply]
  have hu : ∀ᶠ k in atTop, ∀ j, ‖F k j‖ ≤ A j * C := by
    refine Eventually.of_forall fun k j => ?_
    have hA : 0 ≤ A j := by unfold A; positivity
    unfold F
    split
    · rw [norm_mul,Real.norm_of_nonneg hA]
      exact mul_le_mul_of_nonneg_left (hb _ ⟨_,rfl⟩) hA
    · rw [norm_zero]
      exact mul_nonneg hA hC.le
  have hl := tendsto_tsum_of_dominated_convergence
    (f:=F) (g:=fun _ => (0:ℝ)) (ha.mul_right C) hp hu
  rw [tsum_zero] at hl
  refine hl.congr' (Eventually.of_forall fun k => ?_)
  rw [tsum_eq_sum (f:=F k) (s:=range k)
    (fun j hj => if_neg (mt mem_range.mpr hj)),← sum_range_reflect (F k) k]
  refine sum_congr rfl fun j hj => ?_
  have hj' := mem_range.mp hj
  unfold F A
  rw [if_pos (show k-1-j < k by omega),
    show k-1-(k-1-j) = j by omega,
    show k-1-j+1 = k-j by omega]

/-- The same error sequence controls arbitrarily long solutions.
The two input inequalities are exactly the anchor and the scaled
difference estimate, with the constant absorbed in D. -/
theorem price_path_limit {D : ℕ → ℝ} (hD : Tendsto D atTop (𝓝 0))
    {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) (δ : ℕ → ℕ → ℝ)
    (h0 : ∀ n, δ n 0 = 0)
    (hd : ∀ n, ∀ i < k n, 4^(k n-(i+1)) * |δ n (i+1) - δ n i| ≤ D i) :
    Tendsto (fun n => ∑ i ∈ range (k n+1), |δ n i|) atTop (𝓝 0) := by
  refine squeeze_zero (fun n => sum_nonneg (fun i _ => abs_nonneg _)) ?_
    ((price_convolution hD).comp hk)
  intro n
  have h (i : ℕ) (hi : i < k n) :
      |δ n (i+1) - δ n i| ≤ (1/4 : ℝ)^(k n-1-i) * D i := by
    rw [one_div,inv_pow,inv_mul_eq_div,le_div_iff₀ (by positivity),mul_comm]
    rw [show k n-1-i = k n-(i+1) by omega]
    exact hd n i hi
  refine (price_triangle (δ n) _ (h0 n) (k n) h).trans ?_
  exact sum_le_sum fun i _ => le_of_eq (mul_assoc _ _ _).symm

/-- With the original coefficient of the smooth Wilson functional, the
limiting difference of inverse squared couplings is the shift divided by four. -/
theorem price_wilson_limit {k : ℕ → ℕ} (b b' : ℕ → ℕ → ℝ) (d : ℝ)
    (hs : Tendsto (fun n => ∑ i ∈ range (k n+1), |b n i - b' n i|) atTop (𝓝 0)) :
    Tendsto (fun n => b n (k n) - (b' n (k n) - d)) atTop (𝓝 d) ∧
    Tendsto (fun n => b n (k n)/4 - (b' n (k n) - d)/4) atTop (𝓝 (d/4)) := by
  have h : Tendsto (fun n => b n (k n) - b' n (k n)) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine squeeze_zero (fun n => norm_nonneg _) ?_ hs
    intro n
    rw [Real.norm_eq_abs]
    exact single_le_sum (f := fun i => |b n i - b' n i|) (fun _ _ => abs_nonneg _)
      (mem_range.mpr (Nat.lt_succ_self (k n)))
  have hm : Tendsto (fun n => b n (k n) - (b' n (k n) - d)) atTop (𝓝 d) := by
    have g := h.add_const d
    rw [zero_add] at g
    exact g.congr' (Eventually.of_forall fun n => by dsimp; ring)
  refine ⟨hm,?_⟩
  simpa only [sub_div] using hm.div_const 4

end Paper.Occupied
