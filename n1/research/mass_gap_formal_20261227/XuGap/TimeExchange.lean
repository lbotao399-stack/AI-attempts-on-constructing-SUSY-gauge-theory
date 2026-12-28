import XuGap.PolynomialSmear

/-!
# Graded exchange under two compact time smears

The inner integral can be moved between the two legs before taking
the outer integral. Thus only finite-energy inputs enter each integral.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H} (A : CoreField S.resolution.smooth)
variable (e : GapScale) {m : ℕ} {C : ℝ}
variable (h : SliceGrowth (A.corner e) m C)
variable (B : CoreField S.resolution.smooth) (g : SliceGrowth (B.corner e) m C)

theorem CoreField.mean_inner (f : TimeTest) (k : ℕ) (v x : H) :
    ⟪x,A.intervalMean e k v f⟫_ℂ =
    ∫ t, f t * ⟪x,A.intervalVector e k v t⟫_ℂ := by
  rw [intervalMean,← integral_inner (A.interval_integrable e k v f)]
  simp_rw [inner_smul_right]

theorem CoreField.back_inner (f : TimeTest) (j : ℕ) (u x : H) :
    ⟪A.intervalBack e j u f,x⟫_ℂ =
    ∫ t, f t * ⟪A.reverse.intervalVector e j u t,x⟫_ℂ := by
  rw [intervalBack,← inner_conj_symm,← integral_inner (A.interval_conjugate e j u f),
    ← integral_conj]
  simp_rw [inner_smul_right,map_mul,starRingEnd_self_apply,inner_conj_symm]

theorem CoreField.test_pair (f d : TimeTest) (j k : ℕ) (u v : H) :
    ⟪(S.sliceInput e j u : H),(((A.testField e h).smear f *
      (B.testField e g).smear d) (S.sliceInput e k v) : H)⟫_ℂ =
    ⟪A.intervalBack e j u f,B.intervalMean e k v d⟫_ℂ := by
  rw [Module.End.mul_apply,A.test_left,B.test_right]

theorem CoreField.test_commute (f d : TimeTest) (c : ℂ)
    (hc : ∀ t s, f t ≠ 0 → d s ≠ 0 →
      (A.atTime e t).act * (B.atTime e s).act =
      c • ((B.atTime e s).act * (A.atTime e t).act)) :
    (A.testField e h).smear f * (B.testField e g).smear d =
      c • ((B.testField e g).smear d * (A.testField e h).smear f) := by
  have ha := (A.testField e h).smear_bound f
  have hb := (B.testField e g).smear_bound d
  apply (ha.mul hb).slices (hb.mul ha)
  intro j k u v
  rw [A.test_pair,B.test_pair,A.back_inner,A.mean_inner,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  by_cases ht : f t = 0
  · simp [ht]
  rw [mul_left_comm c,B.mean_inner,B.back_inner,← integral_const_mul c]
  congr 1
  apply integral_congr_ae
  filter_upwards with s
  by_cases hs : d s = 0
  · simp [hs]
  rw [mul_left_comm c]
  congr 1
  have hv := DFunLike.congr_fun (hc t s ht hs) (S.sliceInput e k v)
  have he (M N : CoreField S.resolution.smooth) :
      ⟪(M.reverse.act (S.sliceInput e j u) : H),(N.act (S.sliceInput e k v) : H)⟫_ℂ =
        ⟪(S.sliceInput e j u : H),((M.act * N.act) (S.sliceInput e k v) : H)⟫_ℂ :=
    M.reverse.formal _ _
  exact (he (A.atTime e t) (B.atTime e s)).trans (by
    rw [hv,LinearMap.smul_apply,Submodule.coe_smul_of_tower,inner_smul_right]
    exact congrArg (c * ·) (he (B.atTime e s) (A.atTime e t)).symm)

#print axioms XuGap.CoreField.mean_inner
#print axioms XuGap.CoreField.back_inner
#print axioms XuGap.CoreField.test_pair
#print axioms XuGap.CoreField.test_commute

end XuGap
