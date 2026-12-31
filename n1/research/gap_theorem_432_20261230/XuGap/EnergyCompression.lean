import XuGap.BandDecay

/-!
# Operator norm estimates on the external compressions

The first shell common to an external energy n starts strictly
above n. The subsequent tail is a geometric series in norm.
-/

noncomputable section

open MeasureTheory Real Filter Topology

open scoped SchwartzMap FourierTransform ContDiff ENat InnerProductSpace

namespace XuGap

variable {D H P : Type*} [AddCommGroup D] [Module ℂ D]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {E : P → EnergyPieces D H} {A B F : P → ℝ → Module.End ℂ D}

theorem PolynomialCost.external (h : PolynomialCost E A) :
    ∃ (q p : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ w n (a : EnergyInput (E w) n)
      (K : ℝ), 1 ≤ K → ∀ v,
      ‖(E w).read n (A w K (a.includeBand v))‖ ≤ C * K^p * (1+(n:ℝ))^q * ‖v‖ := by
  obtain ⟨q,p,C,hc,ha⟩ := h 2
  refine ⟨q,p,2*C,by positivity,?_⟩
  intro w n a K hk v
  have hp := zero_lt_one.trans_le hk
  refine ((E w).read_bound n _).trans ((mul_le_mul_of_nonneg_left
    ((ha w K hk _).trans (mul_le_mul_of_nonneg_left (a.bound q v)
      (by positivity))) (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_)
  ring

theorem PolynomialCost.bounded (h : PolynomialCost E A) (w : P) (n : ℕ)
    (a : EnergyInput (E w) n) (j : ℕ) :
    ∃ C : ℝ, ∀ v,
    ‖(E w).read n (A w (2^j) (a.includeBand v))‖ ≤ C * ‖v‖ := by
  obtain ⟨q,p,C,_,ha⟩ := h.external
  exact ⟨_,ha w n a (2^j) (one_le_pow₀ (by norm_num))⟩

def PolynomialCost.compress (h : PolynomialCost E A) (w : P) (n : ℕ)
    (a : EnergyInput (E w) n) (j : ℕ) : H →L[ℂ] H :=
  ((E w).read n |>.comp ((A w (2^j)).comp a.includeBand)).mkContinuous
    (h.bounded w n a j).choose (h.bounded w n a j).choose_spec

theorem PolynomialCost.compress_apply (h : PolynomialCost E A) (w : P) (n : ℕ)
    (a : EnergyInput (E w) n) (j : ℕ) (v : H) :
    h.compress w n a j v = (E w).read n (A w (2^j) (a.includeBand v)) := rfl

def firstShell (n : ℕ) := Nat.log 2 (n+1) + 1

theorem firstShell_bounds (n : ℕ) :
    (n:ℝ) ≤ 2^firstShell n ∧ (2:ℝ)^firstShell n ≤ 2*(1+(n:ℝ)) := by
  have h : n+1 < 2^firstShell n := Nat.lt_pow_succ_log_self (by norm_num) (n+1)
  have g := Nat.pow_log_le_self 2 (Nat.succ_ne_zero n)
  constructor
  · exact_mod_cast (show n ≤ 2^firstShell n by omega)
  · rw [firstShell,pow_succ',add_comm (1:ℝ)]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast g) (by norm_num)

theorem PolynomialCost.initial_bound (h : PolynomialCost E A) :
    ∃ (p : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ w n (a : EnergyInput (E w) n),
    ‖h.compress w n a (firstShell n)‖ ≤ C * (1+(n:ℝ))^p := by
  obtain ⟨q,p,C,hc,ha⟩ := h.external
  refine ⟨p+q,C*2^p,by positivity,?_⟩
  intro w n a
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  refine (ha w n a _ (one_le_pow₀ (by norm_num)) v).trans ?_
  have hK := pow_le_pow_left₀ (by positivity) (firstShell_bounds n).2 p
  rw [mul_pow] at hK
  rw [pow_add]
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hK hc) (by positivity : 0 ≤ (1+(n:ℝ))^q))
    (norm_nonneg v)) ?_
  exact le_of_eq (by ring)

theorem PolynomialCost.shell_bound (h : PolynomialCost E A)
    (hδ : BandDecay E (fun w K => A w (2*K) - A w K)) :
    ∃ (q : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ w n (a : EnergyInput (E w) n)
      (j : ℕ), firstShell n ≤ j →
      dist (h.compress w n a j) (h.compress w n a (j+1)) ≤
        C * (1+(n:ℝ))^q * (1/2)^j := by
  obtain ⟨q,C,hc,ha⟩ := hδ 1
  refine ⟨q,C,hc,?_⟩
  intro w n a j hj
  have hk : (n:ℝ) ≤ 2^j := (firstShell_bounds n).1.trans
    (pow_le_pow_right₀ (by norm_num) hj)
  rw [dist_comm,dist_eq_norm]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  rw [sub_apply,PolynomialCost.compress_apply,
    PolynomialCost.compress_apply,pow_succ']
  have hv := ha w n a (2^j) (one_le_pow₀ (by norm_num)) hk v
  rw [pow_one,LinearMap.sub_apply,map_sub] at hv
  rw [one_div,inv_pow,← div_eq_mul_inv, div_mul_eq_mul_div,
    le_div_iff₀ (by positivity : 0 < (2:ℝ)^j),mul_comm _ ((2:ℝ)^j)]
  exact hv

end XuGap
