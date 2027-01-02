import EnergyHierarchy

/-! # From compensated finite-period comparisons to vanishing energy in L¹

The derivative is integrated on two intervals. On the working interval
only the upper endpoint contributes to the upper bound. On the moving
interval the derivative controls the loss in the contraction.
-/
namespace Paper
open Filter Set MeasureTheory
open scoped Topology
noncomputable section
variable {X : Type*} [MeasurableSpace X] {μ ν : Measure X} [IsFiniteMeasure μ]

theorem energy_trace_limit {k : ℕ} (hk : 0 < k) {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1)
    (hν : ν ≤ μ) (u : ℕ → ℕ → ℝ) (e D κ : ℕ → ℕ → X → ℝ)
    {c K d L : ℝ} (hc : 0 < c) (hK : c ≤ K) (hd : 0 < d)
    (hu : ∀ i l, 0 ≤ u i l) (h₀ : ∀ i < k, BddAbove (range (u i)))
    (he : ∀ i l, Integrable (e i l) μ)
    (hi : ∀ i l, Integrable (fun x => e i l x ^ 2) μ)
    (hD : ∀ i l, Integrable (fun x => Real.exp (d * D i l x)) μ)
    (hl : ∀ i l, (∫ x, e i l x^2 ∂μ) + (∫ x, Real.exp (d * D i l x) ∂μ) ≤ L)
    (hs : ∀ B ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ l, ∀ᵐ x ∂μ, D i l x ≤ B → -e i l x ≤ ε)
    (hκ : ∀ i l, ∀ᵐ x ∂μ, c ≤ κ i l x ∧ κ i l x ≤ K)
    (hf : ∀ i l, Integrable (fun x => 4*κ i l x*e i l x) μ)
    (hgap : ∀ i l, (∫ x, 4*κ i l x*e i l x ∂ν) ≤ u i l)
    (hmove : ∀ i l, ∃ τ : Measure X, τ ≤ μ ∧
      u (i+k) l = r * (u i (l+1) - ∫ x, 4*κ i (l+1) x*e i (l+1) x ∂τ)) :
    Tendsto (fun i => ⨆ l, u i l) atTop (𝓝 0) ∧
    ∀ j : ℕ → ℕ, Tendsto (fun i => ∫ x, |e i (j i) x| ∂ν) atTop (𝓝 0) := by
  let E (i : ℕ) := ⨆ l, ∫ x, max (-e i l x) 0 ∂μ
  have hE : Tendsto E atTop (𝓝 0) := energy_negative_sup e D hd he hi hD hl hs
  have hb (i l : ℕ) : (∫ x, max (-e i l x) 0 ∂μ) ≤ E i := by
    apply le_ciSup _ l
    refine ⟨L + μ.real univ,?_⟩
    rintro _ ⟨j,rfl⟩
    have hL := (le_add_of_nonneg_right (integral_nonneg (μ:=μ)
      (fun x => (Real.exp_pos (d*D i j x)).le))).trans (hl i j)
    exact energy_negative_bound (he i j) (hi i j) hL
  have hK' := hc.le.trans hK
  have ht : Tendsto (fun i => r*(4*K)*E i) atTop (𝓝 0) := by
    simpa using hE.const_mul (r*(4*K))
  have hm (i l : ℕ) : u (i+k) l ≤ r * u i (l+1) + r*(4*K)*E i := by
    obtain ⟨τ,hτ,hτ'⟩ := hmove i l
    have hτκ := ((hκ i (l+1)).filter_mono (ae_mono hτ)).mono fun _ hx =>
      And.intro (hc.le.trans hx.1) hx.2
    have hn := energy_trace_move hτ (he i (l+1)) ((hf i (l+1)).mono_measure hτ) hτκ hK'
    rw [hτ',sub_eq_add_neg,mul_add,mul_assoc r (4*K)]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (hn.trans (mul_le_mul_of_nonneg_left (hb i (l+1)) (by positivity))) hr)
  have hU := energy_hierarchy_decay hk hr hr' u h₀ hu ht hm
  have hbU := energy_hierarchy_bound hk hr u h₀ hm
  refine ⟨hU,fun j => ?_⟩
  have ht' : Tendsto (fun i => ((⨆ l, u i l) + 8*K*E i)/(4*c)) atTop (𝓝 0) := by
    simpa using (hU.add (hE.const_mul (8*K))).div_const (4*c)
  refine squeeze_zero (fun i => integral_nonneg fun _ => abs_nonneg _) (fun i => ?_) ht'
  rw [le_div_iff₀ (by positivity),mul_comm]
  exact (energy_trace_l1 hν (he i (j i)) ((hf i (j i)).mono_measure hν) hc
    ((hκ i (j i)).filter_mono (ae_mono hν)) hK).trans
    (add_le_add ((hgap i (j i)).trans (le_ciSup (hbU i) (j i)))
      (mul_le_mul_of_nonneg_left (hb i (j i)) (by positivity)))

end
end Paper
