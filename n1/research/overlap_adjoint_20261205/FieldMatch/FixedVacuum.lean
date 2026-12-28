import FixedIntegral

/-! # From one reflected scalar to polynomially weighted vacuum convergence -/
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
    {C A p c δ B N : ℝ} {m b n : ℕ}

omit [CompleteSpace H] in
theorem fixed_reading_mono (hg : S.cut 0 Ω = Ω) (hc : heatCompatible S R)
    {t d K : ℝ} (ht : 0 ≤ t) (hd : 0 < d) (hk : d ≤ K) (s : ℝ) :
    fixedReading S Ω R t s d ≤ fixedReading S Ω R t s K := by
  have h := congrArg (fun W : H →L[ℂ] H => W Ω) (hc t ht d K hd hk)
  simp only [ContinuousLinearMap.mul_apply,S.cut_ground hg hd.le] at h
  unfold fixedReading
  rw [← h,← ContinuousLinearMap.mul_apply, (S.cut_comm (euclidean_bounded _) d).eq,
    ContinuousLinearMap.mul_apply]
  exact pow_le_pow_left₀ (norm_nonneg _)
    (((S.cut d).le_opNorm _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (S.cut_band d).contraction)) 2

def fixedScalar (S : JointSpectrum H) (Ω : H) (R : ℝ → ℝ → H →L[ℂ] H) (n : ℕ) : Prop :=
  ∃ G : ℝ → ℝ → ℝ,
    (∀ᶠ t in atTop, IntegrableOn (fun s => s^n * G t s) (Ioc 0 1) volume ∧
      ∀ s ∈ Ioc (0:ℝ) 1, Tendsto (fixedReading S Ω R t s) atTop (𝓝 (G t s))) ∧
    Tendsto (fun t => ∫ s in Ioc (0:ℝ) 1, s^n * G t s) atTop (𝓝 0)

omit [CompleteSpace H] in
theorem fixed_scalar_test (hg : S.cut 0 Ω = Ω) (hc : heatCompatible S R)
    (h : fixedScalar S Ω R n) : fixedTest S Ω R n := by
  obtain ⟨G,b,k⟩ := h
  refine ⟨G,?_,k⟩
  filter_upwards [b,eventually_ge_atTop 0] with t ht hp
  refine ⟨ht.1,fun s hs K hk => ge_of_tendsto (ht.2 s hs) ?_⟩
  filter_upwards [eventually_ge_atTop K] with u hu
  exact fixed_reading_mono hg hc hp (zero_lt_one.trans_le hk) hu s

omit [CompleteSpace H] in
theorem fixed_test_vacuum (hg : S.cut 0 Ω = Ω) (hc : heatCompatible S R)
    (h : fixedTest S Ω R n) : fixedVacuum Ω R (n+1) := by
  obtain ⟨G,b,k⟩ := h
  intro ε he
  have hk := k.mul_const ((2:ℝ)^(n+1) * (Real.exp 1)^2)
  rw [zero_mul] at hk
  filter_upwards [b,eventually_ge_atTop 0,hk.eventually (gt_mem_nhds (sq_pos_of_pos he))]
    with t ht hp hε
  intro K hK
  have hn (s : ℝ) (hs : s ∈ Ioc (0:ℝ) 1) : 0 ≤ G t s :=
    (sq_nonneg _).trans (ht.2 s hs 1 le_rfl)
  have lo := fixed_layer (a := (‖R t K Ω‖ / Real.exp 1)^2) hK (sq_nonneg _) ht.1 hn
    (fun s hs => (fixed_lower hg hc hp hK hs.1.le hs.2).trans
      (ht.2 s ⟨hs.1,hs.2.trans (inv_le_one_of_one_le₀ hK)⟩ K hK))
  rw [div_pow,div_le_iff₀ (by positivity : 0 < (Real.exp 1)^2),mul_pow] at lo
  have kp : 0 < K^(n+1) := pow_pos (zero_lt_one.trans_le hK) _
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ ε * K^(n+1))).mp
  rw [mul_pow]
  refine lo.trans ?_
  calc
    _ = ((∫ s in Ioc (0:ℝ) 1, s^n * G t s) * (2^(n+1) * (Real.exp 1)^2)) * K^(n+1) :=
      by ring
    _ ≤ ε^2 * (K^(n+1))^2 := mul_le_mul hε.le
      (le_self_pow₀ (one_le_pow₀ hK) (by decide)) kp.le (sq_nonneg _)

#print axioms XuGap.EnergyUnits.fixed_reading_mono
#print axioms XuGap.EnergyUnits.fixed_scalar_test
#print axioms XuGap.EnergyUnits.fixed_test_vacuum

end EnergyUnits
end XuGap
