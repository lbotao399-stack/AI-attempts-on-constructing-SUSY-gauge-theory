import Recon.Proof.EnergySum
import Recon.Proof.Positive

/-! # The node `Vanish`: the logarithm of the ratio per volume tends to zero

`S` bounds the logarithms in the volume `i`. Then `Q⁻¹ S + n` bounds them in the volume `i + k`,
where `n` comes from the negative part of the energy. -/

noncomputable section
open MeasureTheory Filter Set Topology
open LatticeDag.Energy

namespace Recon.Family.Van

/-- A bound that is multiplied by `q < 1` in each step, up to a small term, tends to zero. -/
theorem contract {k : ℕ} {q T N : ℝ} {n : ℕ → ℝ} {P : ℕ → ℝ → Prop} (hk : 0 < k) (q0 : 0 < q) (q1 : q < 1)
    (mono : ∀ i S S', S ≤ S' → P i S → P i S') (start : ∀ i < k, P i T) (step : ∀ i S, P i S → P (i + k) (q * S + n (i + k)))
    (hN : ∀ i, n i ≤ N) (small : ∀ ε > 0, ∀ᶠ i in atTop, n i ≤ ε) : ∀ ε > 0, ∀ᶠ i in atTop, P i ε := by
  intro ε he
  have p : 0 < 1 - q := sub_pos.2 q1
  set T' := max (max T (N / (1 - q))) 0 with hT
  have t1 : T ≤ T' := (le_max_left _ _).trans (le_max_left _ _)
  have t2 : N ≤ (1 - q) * T' := by
    have : N / (1 - q) ≤ T' := (le_max_right _ _).trans (le_max_left _ _)
    rw [div_le_iff₀ p] at this
    linarith
  have t0 : 0 ≤ T' := le_max_right _ _
  have all : ∀ i, P i T' := fun i => by
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      rcases lt_or_le i k with h | h
      · exact mono i _ _ t1 (start i h)
      · have := step (i - k) T' (ih _ (Nat.sub_lt (lt_of_lt_of_le hk h) hk))
        rw [Nat.sub_add_cancel h] at this
        exact mono i _ _ (by linarith [hN i]) this
  obtain ⟨i₀, h0⟩ := eventually_atTop.1 (small ((1 - q) * (ε / 2)) (by positivity))
  have down : ∀ m i, i₀ + m * k ≤ i → P i (ε / 2 + q ^ m * T') := fun m => by
    induction m with
    | zero => exact fun i _ => mono i _ _ (by rw [pow_zero]; linarith) (all i)
    | succ m ih =>
      intro i h
      rw [Nat.succ_mul] at h
      have := step (i - k) _ (ih (i - k) (by omega))
      rw [Nat.sub_add_cancel (by omega)] at this
      refine mono i _ _ ?_ this
      have := h0 i (by omega)
      rw [pow_succ]
      linarith
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (show 0 < ε / 2 / (T' + 1) by positivity) q1
  refine eventually_atTop.2 ⟨i₀ + m * k, fun i h => mono i _ _ ?_ (down m i h)⟩
  rw [lt_div_iff₀ (by positivity)] at hm
  have := pow_pos q0 m
  linarith

/-- A bound outside a finite set holds at the right end. -/
theorem at_end {a b : ℝ} (hab : a < b) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b)) {s : Set ℝ} (hs : s.Finite) {S : ℝ}
    (h : ∀ x ∈ Icc a b, x ∉ s → f x ≤ S) : f b ≤ S := by
  have t : Tendsto f (𝓝[<] b) (𝓝 (f b)) := ((hf b (right_mem_Icc.2 hab.le)).mono_of_mem_nhdsWithin (Icc_mem_nhdsLT hab))
  have f1 : (s \ {b})ᶜ ∈ 𝓝[<] b := mem_nhdsWithin_of_mem_nhds ((hs.subset diff_subset).isClosed.isOpen_compl.mem_nhds (by simp))
  refine le_of_tendsto t ?_
  filter_upwards [Ioo_mem_nhdsLT hab, f1] with x hx hn
  exact h x (Ioo_subset_Icc_self hx) fun hxs => hn ⟨hxs, hx.2.ne⟩

variable {X : Model} {c : ℕ → ℕ} {D r d : ℕ → ℕ → ℝ → ℝ}

theorem cont (L : Lim X c D r d) (pos : ∀ i l, ∀ x ∈ Icc X.lo X.hi, 0 < r i l x) (i l : ℕ) :
    ContinuousOn (fun x => -(Real.log (r i l x) / X.V i)) (Icc X.lo X.hi) :=
  (((L.hr i l).1.continuousOn.log fun x hx => (pos i l x hx).ne').div_const _).neg

/-- The value at a coupling is at most that at the right end, up to the negative part of the energy. -/
theorem slope (g : X.Good) (L : Lim X c D r d) (pos : ∀ i l, ∀ x ∈ Icc X.lo X.hi, 0 < r i l x)
    (int : ∀ i l, IntegrableOn (en X r d i l) (Icc X.lo X.hi)) {C : ℝ} (hC : ∀ i l, ∀ x ∈ Icc X.lo X.hi, 0 < d i l x ∧ d i l x ≤ C) (i l : ℕ)
    {x : ℝ} (hx : x ∈ Icc X.lo X.hi) : -(Real.log (r i l x) / X.V i) ≤ -(Real.log (r i l X.hi) / X.V i) +
      4 * Real.pi ^ 2 / 3 * C * ∫ y in Icc X.lo X.hi, max (-(en X r d i l y)) 0 := by
  have sub : Icc x X.hi ⊆ Icc X.lo X.hi := Icc_subset_Icc_left hx.1
  have I : IntegrableOn (fun y => 4 * Real.pi ^ 2 / 3 * (d i l y * en X r d i l y)) (Icc x X.hi) :=
    ((int_mul L i l (int i l)).mono_set sub).const_mul _
  have N := (int i l).neg_part
  have ft : ∫ y in Icc x X.hi, 4 * Real.pi ^ 2 / 3 * (d i l y * en X r d i l y) =
      -(Real.log (r i l X.hi) / X.V i) - -(Real.log (r i l x) / X.V i) := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hx.2]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => -(Real.log (r i l x) / X.V i)) (fun y hy => ?_)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hx.2).2 I)
    rw [uIcc_of_le hx.2] at hy
    have hy := sub hy
    refine ((((L.hr i l).1 y hy).differentiableAt.hasDerivAt.log (pos i l y hy).ne').div_const (X.V i)).neg.congr_deriv ?_
    have h2 := log_eq (r := r) g (slope_ne L i l hy)
    rw [logDeriv_apply] at h2
    rw [h2]
    have := (g.V i).ne'
    generalize en X r d i l y = e
    field_simp
    ring
  have C0 : 0 ≤ C := (hC i l x hx).1.le.trans (hC i l x hx).2
  have low : ∫ y in Icc x X.hi, -(4 * Real.pi ^ 2 / 3 * (d i l y * en X r d i l y)) ≤
      ∫ y in Icc x X.hi, 4 * Real.pi ^ 2 / 3 * C * max (-(en X r d i l y)) 0 := by
    refine setIntegral_mono_on I.neg ((N.mono_measure (Measure.restrict_mono sub le_rfl)).const_mul _) measurableSet_Icc fun y hy => ?_
    obtain ⟨d0, d1⟩ := hC i l y (sub hy)
    have m0 := le_max_right (-(en X r d i l y)) 0
    have : -(d i l y * en X r d i l y) ≤ C * max (-(en X r d i l y)) 0 := by
      rw [← mul_neg]
      exact (mul_le_mul_of_nonneg_left (le_max_left _ 0) d0.le).trans (mul_le_mul_of_nonneg_right d1 m0)
    have := mul_le_mul_of_nonneg_left this (show 0 ≤ 4 * Real.pi ^ 2 / 3 by positivity)
    linarith
  rw [integral_neg, ft, integral_const_mul] at low
  have up : ∫ y in Icc x X.hi, max (-(en X r d i l y)) 0 ≤ ∫ y in Icc X.lo X.hi, max (-(en X r d i l y)) 0 :=
    setIntegral_mono_set N (.of_forall fun y => le_max_right _ _) (.of_forall sub)
  have := mul_le_mul_of_nonneg_left up (show 0 ≤ 4 * Real.pi ^ 2 / 3 * C by positivity)
  linarith

end Van

open Van

theorem vanish : Vanish := by
  intro X g c D r d hc L pos int neg ε he
  obtain ⟨a, a0, C, hC⟩ := L.slope
  obtain ⟨G, G0, hG⟩ := Sum.dominated g hc L
  obtain ⟨Q, hQ, hV⟩ := g.volume
  obtain ⟨B, hB⟩ := L.low
  have left : X.lo ∈ Icc X.lo X.hi := left_mem_Icc.2 (lt' g).le
  have right : X.hi ∈ Icc X.lo X.hi := right_mem_Icc.2 (lt' g).le
  have Q0 : 0 < Q := one_pos.trans hQ
  have C0 : 0 < C := a0.trans_le ((hC 0 0 _ left).1.trans (hC 0 0 _ left).2)
  set κ := 4 * Real.pi ^ 2 / 3 * C with hκ
  have κ0 : 0 < κ := by positivity
  -- the largest negative part in the volume `i`, for all `l`
  let I : ℕ → ℕ → ℝ := fun i l => ∫ x in Icc X.lo X.hi, max (-(en X r d i l x)) 0
  have IG (i l) : I i l ≤ G := (hG i l ⟨_, left, (pos i l _ left).ne'⟩).2
  have bdd (i) : BddAbove (range (I i)) := ⟨G, by rintro _ ⟨l, rfl⟩; exact IG i l⟩
  have key := contract (k := X.k) (q := Q⁻¹) (T := ∑ i ∈ Finset.range X.k, |B| / X.V i) (N := κ * G) (n := fun i => κ * ⨆ l, I i l)
    (P := fun i S => ∀ l, ∀ x ∈ Icc X.lo X.hi, -(Real.log (r i l x) / X.V i) ≤ S) (k_pos g) (inv_pos.2 Q0) (inv_lt_one_of_one_lt₀ hQ)
    (fun i S S' h p l x hx => (p l x hx).trans h) (fun i hi l x hx => ?_) (fun i S p l x hx => ?_)
    (fun i => mul_le_mul_of_nonneg_left (ciSup_le (IG i)) κ0.le) (fun δ hδ => ?_) ε he
  · refine key.mono fun i h l x hx => ?_
    have := (L.hr i l).2 x hx
    rw [abs_of_nonneg (neg_nonneg.2 (div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos this.1 this.2) (g.V i).le))]
    exact h l x hx
  · have h1 : -B ≤ Real.log (r i l x) := (Real.le_log_iff_exp_le (pos i l x hx)).2 (hB i hi l x hx)
    have h2 : -(Real.log (r i l x) / X.V i) ≤ |B| / X.V i := by
      rw [← neg_div]
      exact div_le_div_of_nonneg_right (by linarith [le_abs_self B]) (g.V i).le
    exact h2.trans (Finset.single_le_sum (f := fun i => |B| / X.V i) (fun j _ => div_nonneg (abs_nonneg B) (g.V j).le) (Finset.mem_range.2 hi))
  · obtain ⟨s, hs, st⟩ := L.step i l
    have e : -(Real.log (r (i + X.k) l X.hi) / X.V (i + X.k)) ≤ Q⁻¹ * S := by
      refine at_end g.lt ((cont L pos (i + X.k) l).mono (inner_sub g)) hs fun y hy hn => ?_
      obtain ⟨z, hz, h⟩ := st y hy hn
      rw [h, hV]
      have := mul_le_mul_of_nonneg_left (p (l + 1) z hz) (inv_pos.2 Q0).le
      refine le_of_eq_of_le ?_ this
      have := (g.V i).ne'
      field_simp
    refine (slope g L pos int (fun i l y hy => ⟨a0.trans_le (hC i l y hy).1, (hC i l y hy).2⟩) (i + X.k) l hx).trans (add_le_add e ?_)
    exact mul_le_mul_of_nonneg_left (le_ciSup (bdd (i + X.k)) l) κ0.le
  · filter_upwards [neg (δ / κ) (by positivity)] with i hi
    have := mul_le_mul_of_nonneg_left (ciSup_le hi : ⨆ l, I i l ≤ δ / κ) κ0.le
    rwa [mul_div_cancel₀ _ κ0.ne'] at this

example : Vanish := vanish

end Recon.Family
#print axioms Recon.Family.vanish
