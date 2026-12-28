import XuGap.MassRim

/-!
# Quantitative suppression near the light cone

p is the power for squared low-band norms. q is the cost for squared
matrix entries of the inverse boost. The cubic grid leaves p−q−3
positive powers. Measures of point fields need not be finite globally.
-/
noncomputable section
open MeasureTheory Real Filter Topology Set
open scoped ENNReal
namespace XuGap
variable {Λ : Type*} {μ : Λ → Measure (ℝ × Spatial)} {p q : ℕ} {C r : ℝ}

def BoostGrowth (μ : Λ → Measure (ℝ × Spatial)) (p q : ℕ) (C r : ℝ) : Prop :=
  ∀ l (n : ℕ), 0 < n → ∀ u : Spatial, ‖u‖ = 1 → ∀ b : ℝ, 0 < b → b ≤ r →
    μ l (aimedCap n u b) ≤ ENNReal.ofReal ((n:ℝ)^q*C*b^p)

theorem rim_power_identity {d n : ℕ} (hn : 0 < n) (hp : p = q+3+d) (C b : ℝ) :
    27*(n:ℝ)^3 * ((n:ℝ)^q*C*(3*b/n)^p) =
      (27*C*3^p/(n:ℝ)^d)*b^p := by
  rw [div_pow,mul_pow]
  have h : (n:ℝ)^p = (n:ℝ)^q * (n:ℝ)^3 * (n:ℝ)^d := by rw [hp,pow_add,pow_add]
  rw [h]
  have hn' : 0 < (n:ℝ) := by positivity
  field_simp
  ring

theorem BoostGrowth.rim {d n : ℕ} (h : BoostGrowth μ p q C r)
    (hp : p = q+3+d) (hc : 0 ≤ C) (hn : 0 < n) (l : Λ)
    {b : ℝ} (hb : 0 < b) (hr : 3*b/n ≤ r) :
    μ l (rimCap b n) ≤ ENNReal.ofReal ((27*C*3^p/(n:ℝ)^d)*b^p) := by
  let f (i : SkyBin n) := aimedCap n (skyAxis n i) (3*b/n)
  let w := (n:ℝ)^q*C*(3*b/n)^p
  have hw : 0 ≤ w := by unfold w; positivity
  calc
    _ ≤ μ l (⋃ i, f i) := measure_mono (rim_cover hn hb)
    _ ≤ ∑ i, μ l (f i) := measure_iUnion_fintype_le _ _
    _ ≤ ∑ _i : SkyBin n, ENNReal.ofReal w := Finset.sum_le_sum (fun i _ =>
      h l n hn _ (skyAxis_unit n i) _ (by positivity) hr)
    _ = ENNReal.ofReal (↑(Fintype.card (SkyBin n))*w) := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => hw),Finset.sum_const,
        Finset.card_univ,nsmul_eq_mul]
    _ ≤ _ := ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right (rim_count hn) hw).trans_eq
      (rim_power_identity hn hp C b))

theorem BoostGrowth.rim_ratio {d n : ℕ} (h : BoostGrowth μ p q C r)
    (hp : p = q+3+d) (hc : 0 ≤ C) (hn : 0 < n) (l : Λ)
    {b : ℝ} (hb : 0 < b) (hr : 3*b/n ≤ r) :
    (μ l).real (rimCap b n)/b^p ≤ 27*C*3^p/(n:ℝ)^d := by
  rw [div_le_iff₀ (pow_pos hb _)]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (h.rim hp hc hn l hb hr)).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

theorem BoostGrowth.null_zero {d : ℕ} (h : BoostGrowth μ p q C r)
    (hp : p = q+3+d) (hd : 0 < d) (hc : 0 ≤ C) (hr : 0 < r) (l : Λ) {b : ℝ} (hb : 0 < b) :
    μ l {x | x ∈ futureCap b ∧ massSquare x = 0} = 0 := by
  have hw : Tendsto (fun n : ℕ => 3*b/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hg : Tendsto (fun n : ℕ => (n:ℝ)^d) atTop atTop :=
    (tendsto_pow_atTop hd.ne').comp tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun n : ℕ => (27*C*3^p/(n:ℝ)^d)*b^p) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      ((tendsto_const_nhds (x := 27*C*3^p)).div_atTop hg).mul_const (b^p)
  have ht := ENNReal.tendsto_ofReal hl
  rw [ENNReal.ofReal_zero] at ht
  apply le_bot_iff.mp
  apply ge_of_tendsto ht
  filter_upwards [eventually_gt_atTop 0,hw.eventually (gt_mem_nhds hr)] with n hn he
  refine le_trans (measure_mono ?_) (h.rim hp hc hn l hb (le_of_lt he))
  exact fun _ hx => ⟨hx.1,hx.2.trans_le (sq_nonneg _)⟩

#print axioms XuGap.rim_power_identity
#print axioms XuGap.BoostGrowth.rim
#print axioms XuGap.BoostGrowth.rim_ratio
#print axioms XuGap.BoostGrowth.null_zero
end XuGap
