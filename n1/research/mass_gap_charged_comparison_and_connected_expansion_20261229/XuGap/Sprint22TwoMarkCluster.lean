import XuGap.Sprint22LocalizedCover

/-! Separation on the physical torus for a fixed pair of profiles.
The split coordinate and both windings may change from entry to entry.
The exponent two in the incoming budget is used only once. -/
noncomputable section
namespace XuGap.Sprint22
open Real Filter Finset
open scoped Topology

/-- Both arguments reach the same root within C (1+n) / R. The selected
coordinate separates them modulo *all* lattice periods. R is the inverse
length scale. The second profile need not use the first profile's lift. -/
def Bridge {p : ℕ} (m C n : ℕ) (δ R : ℝ) (o : Site p) : Prop :=
  ∃ (x : Fin p) (i j : ℤ) (y z : ℝ),
    (x = o.1 ∨ x = o.2.1 ∨ x = o.2.2.1 ∨ x = o.2.2.2) ∧
    (∀ k : ℤ, δ ≤ |y - z - k * (p : ℝ) / m|) ∧
    |y - (x.val + i * (p : ℝ)) / m| ≤ (C : ℝ) * (1 + n) / R ∧
    |z - (x.val + j * (p : ℝ)) / m| ≤ (C : ℝ) * (1 + n) / R

theorem bridge_cover {p m C n : ℕ} {δ R : ℝ} {o : Site p}
    (hC : 0 < C) (hR : 0 < R) (b : Bridge m C n δ R o) :
    δ / (2 * (C : ℝ)) * R - 1 ≤ (n : ℝ) := by
  obtain ⟨x,i,j,y,z,_,hgap,hy,hz⟩ := b
  have h : δ ≤ (C : ℝ) * (1 + n) / R + (C : ℝ) * (1 + n) / R := by
    refine (hgap (i - j)).trans ?_
    rw [show y - z - ((i - j : ℤ) : ℝ) * p / m =
      (y - (x.val + i * (p : ℝ)) / m) - (z - (x.val + j * (p : ℝ)) / m) by
        push_cast
        ring]
    exact (abs_sub _ _).trans (add_le_add hy hz)
  rw [← add_div, le_div_iff₀ hR] at h
  rw [sub_le_iff_le_add, div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0:ℝ) < 2 * C)]
  linarith

theorem Layer.separated {p m B C : ℕ} [NeZero p] {E A δ R : ℝ}
    (F : Layer p m B C E A) (hm : 0 < m) (hC : 0 < C) (hR : 0 < R)
    (hb : ∀ o n, F.fee o n ≠ 0 → Bridge m C n δ R o) :
    F.total ≤ coverPrice B C * (m : ℝ) ^ 4 * A * E *
      (exp 1 * exp (-(δ / (2 * (C : ℝ)) * R))) := by
  let t := ⌈δ / (2 * (C : ℝ)) * R - 1⌉₊
  have hz : ∑ n ∈ range t, ∑ o, F.fee o n = 0 := by
    refine sum_eq_zero fun n hn => sum_eq_zero fun o _ => ?_
    exact by_contra fun h => (Nat.not_le.mpr (mem_range.mp hn))
      (Nat.ceil_le.mpr (bridge_cover hC hR (hb o n h)))
  have hs : Summable (fun n => ∑ o, F.fee o n) := by
    simpa only [Nat.add_zero] using (F.cover_tail hm 0).1
  unfold Layer.total
  rw [← Summable.tsum_finsetSum (f := F.fee) (s := univ) (fun o _ => F.at_root hm o),
    ← hs.sum_add_tsum_nat_add t, hz, zero_add]
  refine (F.cover_tail hm t).2.trans (mul_le_mul_of_nonneg_left ?_ ?_)
  · rw [← exp_nat_mul, ← exp_add, exp_le_exp]
    have ht : δ / (2 * (C : ℝ)) * R - 1 ≤ (t : ℝ) := Nat.le_ceil _
    linarith
  · have := coverPrice_nonneg B C
    have := F.budget_nonneg
    have := F.factor_nonneg
    positivity

/-- All fixed powers of scale growth can be included in q. -/
theorem cluster_summable {q a μ : ℝ} (hq : 0 ≤ q) (ha : 0 < a) (hμ : 1 < μ) :
    Summable (fun s : ℕ => q ^ s * exp (-(a * μ ^ s))) := by
  have hg : Tendsto (fun s : ℕ => a * (μ - 1) * μ ^ s) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hμ).const_mul_atTop (mul_pos ha (sub_pos.mpr hμ))
  have hlim : Tendsto (fun s : ℕ => q * exp (-(a * (μ - 1) * μ ^ s))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_exp_neg_atTop_nhds_zero.comp hg).const_mul q
  refine summable_of_ratio_norm_eventually_le (r := (1 : ℝ) / 2) (by norm_num) ?_
  filter_upwards [hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/2))] with s hs
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    abs_of_nonneg (by positivity)]
  calc
    _ = (q * exp (-(a * (μ - 1) * μ ^ s))) * (q ^ s * exp (-(a * μ ^ s))) := by
      rw [pow_succ, pow_succ, mul_mul_mul_comm q, ← exp_add,
        show -(a * (μ - 1) * μ ^ s) + -(a * μ ^ s) = -(a * (μ ^ s * μ)) by ring]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hs.le (by positivity)

def clusterPrice (B C m L : ℕ) (δ μ G : ℝ) : ℝ :=
  coverPrice B C * (m : ℝ) ^ 4 * exp 1 *
    ∑' s : ℕ, ((L : ℝ) ^ 4 * G) ^ s * exp (-(δ / (2 * (C : ℝ)) * μ ^ s))

/-- A single fixed pair of profiles, as opposed to a filled torus. Only
scales in S need suppliers. Their arrays, roots and supports are free to
depend on both d and the cutoff. ε may include the cutoff gain. -/
theorem two_mark_period_sum {d m L B C : ℕ} [NeZero d] [NeZero m] [NeZero L]
    {δ μ G ε : ℝ} (hC : 0 < C) (hδ : 0 < δ) (hμ : 1 < μ) (hG : 0 ≤ G)
    (hε : 0 ≤ ε) (S : Finset ℕ) (bill : ℕ → ℝ)
    (h : ∀ s ∈ S, ∃ F : Layer (d * (m * L ^ s)) (m * L ^ s) B C (ε * G ^ s) 1,
      bill s ≤ F.total ∧ ∀ o n, F.fee o n ≠ 0 → Bridge (m * L ^ s) C n δ (μ ^ s) o) :
    ∑ s ∈ S, bill s ≤ clusterPrice B C m L δ μ G * ε := by
  let f := fun s : ℕ => ((L : ℝ) ^ 4 * G) ^ s * exp (-(δ / (2 * (C : ℝ)) * μ ^ s))
  have hs : Summable f := cluster_summable (by positivity) (by positivity) hμ
  let K := coverPrice B C * (m : ℝ) ^ 4 * exp 1 * ε
  have hP := coverPrice_nonneg B C
  have hstep : ∀ s ∈ S, bill s ≤ K * f s := by
    intro s hS
    obtain ⟨F,hF,hb⟩ := h s hS
    have hμ0 : 0 < μ := by linarith
    have hm : 0 < m * L ^ s := Nat.pos_of_ne_zero (NeZero.ne _)
    refine hF.trans ((F.separated hm hC (pow_pos hμ0 s) hb).trans_eq ?_)
    unfold K f
    push_cast
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul (L : ℝ), Nat.mul_comm s 4]
    ring
  calc
    _ ≤ ∑ s ∈ S, K * f s := sum_le_sum hstep
    _ = K * ∑ s ∈ S, f s := (mul_sum _ _ _).symm
    _ ≤ K * ∑' s, f s := mul_le_mul_of_nonneg_left
      (hs.sum_le_tsum S (fun s _ => by unfold f; positivity)) (by unfold K; positivity)
    _ = _ := by unfold K f clusterPrice; ring

end XuGap.Sprint22
end

#print axioms XuGap.Sprint22.bridge_cover
#print axioms XuGap.Sprint22.Layer.separated
#print axioms XuGap.Sprint22.cluster_summable
#print axioms XuGap.Sprint22.two_mark_period_sum
