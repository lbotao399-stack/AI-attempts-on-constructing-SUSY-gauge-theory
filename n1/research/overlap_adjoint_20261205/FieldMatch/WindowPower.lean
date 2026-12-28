import FixedPrice

/-!
# A single growing energy band and a polynomially weighted vacuum estimate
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

def windowVacuum (Ω : H) (R : ℝ → ℝ → H →L[ℂ] H) (a p C : ℝ) : Prop :=
  ∀ᶠ t : ℝ in atTop, ‖R t (Real.exp (a*t)) Ω‖ ≤ C * Real.exp (-p*t)

def windowWeighted (Ω : H) (R : ℝ → ℝ → H →L[ℂ] H) (p C : ℝ) (n : ℕ) : Prop :=
  ∀ᶠ t : ℝ in atTop, ∀ K : ℝ, 1 ≤ K → ‖R t K Ω‖ ≤ C * Real.exp (-p*t) * K^n

omit [CompleteSpace H] in
theorem window_inside (hg : S.cut 0 Ω = Ω) (hc : heatCompatible S R)
    (hv : windowVacuum Ω R a p C) :
    ∀ᶠ t in atTop, ∀ K, 0 < K → K ≤ Real.exp (a*t) →
      ‖R t K Ω‖ ≤ C * Real.exp (-p*t) := by
  filter_upwards [hv,eventually_ge_atTop 0] with t ht ht'
  intro K hK hk
  have h := congrArg (fun W : H →L[ℂ] H => W Ω) (hc t ht' K _ hK hk)
  simp only [ContinuousLinearMap.mul_apply,S.cut_ground hg hK.le] at h
  rw [← h]
  exact ((S.cut K).le_opNorm _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (S.cut_band K).contraction).trans ht)

omit [CompleteSpace H] in
theorem window_fixed (hg : S.cut 0 Ω = Ω) (hc : heatCompatible S R)
    (ha : 0 < a) (hv : windowVacuum Ω R a p C) (K : ℝ) (hk : 1 ≤ K) :
    ∀ᶠ t in atTop, ‖R t K Ω‖ ≤ C * Real.exp (-p*t) := by
  filter_upwards [window_inside hg hc hv,eventually_ge_atTop (K/a)] with t ht et
  apply ht _ (zero_lt_one.trans_le hk)
  have h := (div_le_iff₀ ha).mp et
  linarith [Real.add_one_le_exp (a*t)]

theorem window_tail (ha : 0 < a) (N p : ℝ) :
    ∃ j : ℕ, ∀ t : ℝ, 0 ≤ t → ∀ K, Real.exp (a*t) ≤ K →
      Real.exp (N*t) ≤ Real.exp (-p*t)*K^j := by
  obtain ⟨j,hj⟩ := exists_nat_gt ((N+p)/a)
  have h := (div_lt_iff₀ ha).mp hj
  refine ⟨j,fun t ht K hk => ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Real.exp_pos _).le hk j) (Real.exp_pos _).le)
  rw [← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp]
  nlinarith [mul_le_mul_of_nonneg_right h.le ht]

omit [CompleteSpace H] in
theorem window_weighted (hg : S.cut 0 Ω = Ω) (hc : heatCompatible S R)
    (ha : 0 < a) (hC : 0 ≤ C) (hv : windowVacuum Ω R a p C)
    (hx : heatGrowth R B N m) :
    ∃ (D : ℝ) (n : ℕ), 0 ≤ D ∧ windowWeighted Ω R p D n := by
  obtain ⟨j,hj⟩ := window_tail ha N p
  have hB := hx.1
  refine ⟨C+B*‖Ω‖,m+j,by positivity,?_⟩
  filter_upwards [window_inside hg hc hv,hx.2,eventually_ge_atTop 0] with t ht hp h0
  intro K hk
  have hk' := zero_lt_one.trans_le hk
  rcases le_total K (Real.exp (a*t)) with h | h
  · exact (ht K hk' h).trans ((mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by positivity : 0 ≤ B*‖Ω‖)) (Real.exp_pos _).le).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hk)))
  calc
    ‖R t K Ω‖ ≤ B * Real.exp (N*t) * K^m * ‖Ω‖ :=
      ((R t K).le_opNorm Ω).trans (mul_le_mul_of_nonneg_right (hp K hk) (norm_nonneg _))
    _ ≤ B * (Real.exp (-p*t) * K^j) * K^m * ‖Ω‖ := by
      gcongr
      exact hj t h0 K h
    _ = B * ‖Ω‖ * Real.exp (-p*t) * K^(m+j) := by rw [pow_add]; ring
    _ ≤ _ := by gcongr; exact le_add_of_nonneg_left hC

omit [CompleteSpace H] in
theorem window_of_heat (hg : S.cut 0 Ω = Ω) (hc : heatCompatible S R)
    (hv : heatBound S Ω R C p) :
    windowVacuum Ω R (1/2) p (Real.exp 1 * C) := by
  filter_upwards [heat_vacuum_bound hg hc hv,eventually_ge_atTop 0] with t ht hp
  have h : 1 ≤ Real.exp (1/2*t) := Real.one_le_exp_iff.mpr (by positivity)
  specialize ht _ h
  rw [← Real.exp_add,show -t/2+1/2*t = 0 by ring,Real.exp_zero,← mul_assoc] at ht
  exact ht

#print axioms XuGap.EnergyUnits.window_inside
#print axioms XuGap.EnergyUnits.window_fixed
#print axioms XuGap.EnergyUnits.window_tail
#print axioms XuGap.EnergyUnits.window_weighted
#print axioms XuGap.EnergyUnits.window_of_heat

end EnergyUnits
end XuGap
