import ChargeLimit.TubeMoment

/-! Compactly supported product tests separate continuous functions.
The empty product is included. -/
noncomputable section
open Paper Complex MeasureTheory Filter
open scoped SchwartzMap Topology
namespace ChargeLimit.Ordered

theorem packet_separate {k : ℕ} {F : Points k → ℂ} (hc : Continuous F)
    (h : ∀ g : Fin k → 𝓢(Space,ℂ), (∀ j, HasCompactSupport (⇑(g j))) →
      (∫ y, packet g y * F y) = 0) (x : Points k) : F x = 0 := by
  by_contra hx
  let q := starRingEnd ℂ (F x)
  have hp : 0 < (q * F x).re := by
    rw [mul_comm,mul_conj,ofReal_re]
    exact Complex.normSq_pos.mpr hx
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp ((isOpen_lt continuous_const
    (continuous_re.comp (continuous_const.mul hc))).mem_nhds hp)
  let b (i : Fin k) : ContDiffBump (x i) := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  let g : Fin k → 𝓢(Space,ℂ) := fun i =>
    ((b i).hasCompactSupport.comp_left (g:=Complex.ofReal) (by simp)).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp (b i).contDiff)
  have hg (j) : HasCompactSupport (⇑(g j)) :=
    (b j).hasCompactSupport.comp_left (g:=Complex.ofReal) (by simp)
  have ho : packet g x = 1 := by
    refine Finset.prod_eq_one fun i _ => ?_
    change (b i (x i):ℂ) = 1
    rw [(b i).one_of_mem_closedBall (Metric.mem_closedBall_self (b i).rIn_pos.le),ofReal_one]
  let G := fun y => q * (packet g y * F y)
  have hcG : Continuous G := continuous_const.mul ((packet_smooth g).continuous.mul hc)
  have hiG : Integrable G := hcG.integrable_of_hasCompactSupport
    (((packet_compact hg).mul_right).mul_left)
  have hG (y) : 0 ≤ (G y).re := by
    have he : packet g y = ((∏ i, b i (y i) : ℝ):ℂ) := by rw [ofReal_prod]; rfl
    rw [show G y = packet g y * (q * F y) from mul_left_comm ..,he,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
    by_cases hy : dist y x < r
    · exact mul_nonneg (Finset.prod_nonneg (fun i _ => (b i).nonneg))
        (le_of_lt (hs (Metric.mem_ball.mpr hy)))
    · rw [dist_pi_lt_iff hr] at hy
      push Not at hy
      obtain ⟨i,hi⟩ := hy
      rw [Finset.prod_eq_zero (Finset.mem_univ i) ((b i).zero_of_le_dist hi),zero_mul]
  have he : (∫ y, (G y).re) = 0 := by
    refine (integral_re hiG).trans ?_
    change (∫ y, G y).re = 0
    simp only [G,integral_const_mul,h g hg,mul_zero,Complex.zero_re]
  have hz := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hG) hiG.re).mp he
  have hx' : (G x).re = 0 := congrFun
    (Measure.eq_of_ae_eq hz (continuous_re.comp hcG) continuous_const) x
  exact hp.ne' (by simpa only [G,ho,one_mul] using hx')

end ChargeLimit.Ordered
