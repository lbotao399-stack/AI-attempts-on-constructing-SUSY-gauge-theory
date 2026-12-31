import ChargeLimit.VacuumPressure

/-! A contraction in the period index with a simultaneous shift
in the ultraviolet offset. No interchange of the limits is needed. -/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology
namespace ChargeLimit.Selection
variable {a b x y d k V : ℝ} {r e : ℝ → ℝ}

abbrev Array2 := ℕ → ℕ → ℝ

def Vanishes (u : Array2) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ l, u i l ≤ ε

namespace Vanishes
variable {u v : Array2} (h : Vanishes u)
include h

lemma mono (b : ∀ i l, v i l ≤ u i l) : Vanishes v := by
  intro ε he
  filter_upwards [h ε he] with i hi
  exact fun l => (b i l).trans (hi l)

lemma add (g : Vanishes v) : Vanishes (fun i l => u i l + v i l) := by
  intro ε he
  filter_upwards [h _ (half_pos he),g _ (half_pos he)] with i hi hj
  intro l
  exact (add_le_add (hi l) (hj l)).trans_eq (add_halves _)

lemma scale {c : ℝ} (hc : 0 < c) : Vanishes (fun i l => c * u i l) := by
  intro ε he
  filter_upwards [h _ (div_pos he hc)] with i hi
  intro l
  exact (mul_le_mul_of_nonneg_left (hi l) hc.le).trans_eq (mul_div_cancel₀ _ hc.ne')

lemma along (b : ∀ i l, 0 ≤ u i l) (l : ℕ → ℕ) :
    Tendsto (fun i => u i (l i)) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [h _ (half_pos he)] with i hi
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (b _ _)]
  exact (hi _).trans_lt (half_lt_self he)

end Vanishes

structure Recursion (u v : Array2) (m : ℕ) (r : ℝ) : Prop where
  step : 0 < m
  nonneg : 0 ≤ r
  contract : r < 1
  seed : ∃ C, ∀ i, i < m → ∀ l, u i l ≤ C
  error : ∃ K, ∀ i l, v i l ≤ K
  shift : ∀ i l, u (i+m) l ≤ r * u i (l+1) + v i (l+1)

namespace Recursion
variable {u v : Array2} {m : ℕ} {r : ℝ} (h : Recursion u v m r)
include h

lemma bounded : ∃ M, ∀ i l, u i l ≤ M := by
  obtain ⟨C,hc⟩ := h.seed
  obtain ⟨K,hk⟩ := h.error
  let M := max C (K / (1-r))
  have he : K ≤ M * (1-r) := (div_le_iff₀ (sub_pos.mpr h.contract)).mp (le_max_right _ _)
  refine ⟨M,fun i => ?_⟩
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro l
    by_cases hi : i < m
    · exact (hc i hi l).trans (le_max_left _ _)
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hi)
    rw [add_comm] at hj
    subst i
    refine (h.shift j l).trans ?_
    have hu := ih j (Nat.lt_add_of_pos_right h.step) (l+1)
    linarith only [mul_le_mul_of_nonneg_left hu h.nonneg,hk j (l+1),he]

theorem vanishes (hv : Vanishes v) : Vanishes u := by
  obtain ⟨M,hm⟩ := h.bounded
  intro ε he
  have hp := half_pos he
  obtain ⟨i,hi⟩ := eventually_atTop.mp (hv _ (mul_pos (sub_pos.mpr h.contract) hp))
  have hb (n j : ℕ) (hj : i + n*m ≤ j) (l : ℕ) : u j l ≤ r^n * M + ε/2 := by
    induction n generalizing j l with
    | zero => simpa using (hm j l).trans (le_add_of_nonneg_right hp.le)
    | succ n ih =>
      rw [Nat.succ_mul,← Nat.add_assoc] at hj
      obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le
        ((Nat.le_add_left m (i+n*m)).trans hj)
      rw [add_comm] at hk
      subst j
      have hk' := Nat.le_of_add_le_add_right hj
      have hu := ih k hk' (l+1)
      refine (h.shift k l).trans ?_
      rw [pow_succ]
      linarith only [mul_le_mul_of_nonneg_left hu h.nonneg,
        hi k ((Nat.le_add_right i _).trans hk') (l+1)]
  have hl := (tendsto_pow_atTop_nhds_zero_of_lt_one h.nonneg h.contract).mul_const M
  rw [zero_mul] at hl
  obtain ⟨n,hn⟩ := (hl.eventually (gt_mem_nhds hp)).exists
  filter_upwards [eventually_ge_atTop (i+n*m)] with j hj
  exact fun l => (hb n j hj l).trans ((add_le_add_left hn.le _).trans_eq (add_halves _))

end Recursion
end ChargeLimit.Selection
