import WindowPower

/-!
# Recover the power on operator blocks from the weighted vacuum column
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits

set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5200

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H} {Ω : H}
    {R : ℝ → ℝ → H →L[ℂ] H} {Q : ℝ → Set (H →L[ℂ] H)}
    {C A p c δ B N a : ℝ} {m b n : ℕ}

theorem window_scaled {t T : ℝ} (sel : heatSelection R δ b t T)
    (large : Real.exp (-δ*t)*T^b < ‖R t T‖) (nb : n ≤ b) (hC : 0 ≤ C)
    (hv : ∀ K, 1 ≤ K → ‖R t K Ω‖ ≤ C * Real.exp (-p*t) * K^n) (j : ℕ) :
    ‖star (heatScaled R t T j) Ω‖ ≤ C * (1+(j:ℝ))^n * Real.exp ((δ-p)*t) := by
  have hj : 1 ≤ 1+(j:ℝ) := by simp
  have ht := sel.2.1
  have hp := zero_lt_one.trans_le ht
  rw [heatScaled,heatWord,star_smul,star_star,ContinuousLinearMap.smul_apply,norm_smul,
    norm_star,Complex.norm_real,norm_inv,Real.norm_of_nonneg (norm_nonneg _),
    inv_mul_le_iff₀ (heat_positive sel)]
  refine (hv _ (one_le_mul_of_one_le_of_one_le hj ht)).trans ?_
  rw [mul_pow]
  have eb : Real.exp (-δ*t) * T^n ≤ ‖R t T‖ :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht nb) (Real.exp_pos _).le).trans large.le
  refine le_trans ?_ (mul_le_mul_of_nonneg_right eb (by positivity :
    0 ≤ C * (1+(j:ℝ))^n * Real.exp ((δ-p)*t)))
  rw [show -p*t = -δ*t + (δ-p)*t by ring,Real.exp_add]
  exact le_of_eq (by ring)

theorem window_decay {u E : ℕ → ℝ} (hu : Tendsto u atTop atTop)
    (sel : ∀ i, heatSelection R δ b (u i) (E i))
    (large : ∀ i, Real.exp (-δ*u i) * E i ^ b < ‖R (u i) (E i)‖)
    (nb : n ≤ b) (hC : 0 ≤ C) (hd : δ < p) (hv : windowWeighted Ω R p C n)
    (j : ℕ) : Tendsto (fun i => ‖star (heatScaled R (u i) (E i) j) Ω‖) atTop (𝓝 0) := by
  have lim := ((trace_exponential (sub_neg.mpr hd)).comp hu).const_mul (C * (1+(j:ℝ))^n)
  rw [mul_zero] at lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [hu.eventually hv] with i hi
  exact window_scaled (sel i) (large i) nb hC hi j

theorem window_lift {hg : S.cut 0 Ω = Ω} (hc : heatCompatible S R)
    (hm : heatMeasured S Ω Q A) (hs : heatShort hg Q R c) (cp : 0 ≤ c)
    (hv : windowWeighted Ω R p C n) (hC : 0 ≤ C) (hd : δ < p)
    (hx : heatGrowth R B N m) (gap : 4*(N+δ) < (b:ℝ)) (nb : n ≤ m+b) :
    ∀ᶠ t in atTop, ∀ K : ℝ, 1 ≤ K → ‖R t K‖ ≤ 2 * Real.exp (-δ*t) * K^(m+b) := by
  by_contra bad
  have fail : ∃ᶠ t in atTop, ∃ K : ℝ, 1 ≤ K ∧ 2 * Real.exp (-δ*t) * K^(m+b) < ‖R t K‖ := by
    unfold Filter.Frequently
    simpa only [not_exists,not_and,not_lt] using bad
  have selected : ∃ᶠ t in atTop, ∃ T, heatSelection R δ (m+b) t T ∧
      Real.exp (-δ*t) * T^(m+b) < ‖R t T‖ :=
    (fail.and_eventually (heat_select_above hx gap)).mono (fun _ k => k.2 _ le_rfl k.1)
  choose u hu using fun i : ℕ => frequently_atTop.mp selected (i:ℝ)
  choose E hE using fun i => (hu i).2
  have lim := tendsto_atTop_mono (fun i => (hu i).1) tendsto_natCast_atTop_atTop
  exact heat_impossible_decay hc hm hs cp
    (window_decay lim (fun i => (hE i).1) (fun i => (hE i).2) nb hC hd hv)
    (fun i => (hE i).1) lim

theorem window_control {hg : S.cut 0 Ω = Ω} (hc : heatCompatible S R)
    (hm : heatMeasured S Ω Q A) (hs : heatShort hg Q R c) (cp : 0 ≤ c)
    (ha : 0 < a) (hC : 0 ≤ C) (hv : windowVacuum Ω R a p C)
    (hd : δ < p) (hp : 0 < δ) (hx : heatGrowth R B N m) :
    ∃ k : ℕ, heatControl S R δ k := by
  obtain ⟨D,n,hD,hw⟩ := window_weighted hg hc ha hC hv hx
  obtain ⟨j,hj⟩ := exists_nat_gt (4*(N+δ))
  have gap : 4*(N+δ) < ((max j n : ℕ):ℝ) := hj.trans_le (Nat.cast_le.mpr (le_max_left _ _))
  have h := window_lift hc hm hs cp hw hD hd hx gap
    ((le_max_right _ _).trans (Nat.le_add_left _ _))
  refine ⟨m+max j n,?_,fun _ d => heat_fixed_band hc hp h d⟩
  filter_upwards [h,eventually_ge_atTop 0] with t ht ht'
  obtain ⟨Y,hy,hc',eq⟩ := heat_weighted hc ht' (by positivity) ht
  rw [heatOperator,hy.limUnder_eq]
  exact ⟨ht,hy,hc',eq⟩

#print axioms XuGap.EnergyUnits.window_scaled
#print axioms XuGap.EnergyUnits.window_decay
#print axioms XuGap.EnergyUnits.window_lift
#print axioms XuGap.EnergyUnits.window_control

end EnergyUnits
end XuGap
