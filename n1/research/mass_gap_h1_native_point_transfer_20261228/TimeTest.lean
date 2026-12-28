import D4Bridge.ScaledClock

/-! Integration by parts on the two original physical cutoffs. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open ActualUltraPreHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : JointSpectrum H)
    (e : ℕ → ℝ) (D : ℕ → ℕ → ℕ → H →L[ℂ] H)
    (he : ∀ i, 0 < e i)

def timeTest (f : SpaceTest) : SpaceTest := Complex.I • (SchwartzMap.pderivCLM ℂ (axis 0) f)

theorem test_local {η : ℝ} {f : SpaceTest} (hf : LocalTest η f) (v : Momentum) :
    LocalTest η (SchwartzMap.pderivCLM ℂ v f) := by
  apply Set.Subset.trans _ hf
  apply closure_minimal _ (isClosed_tsupport _)
  intro x hx
  apply tsupport_fderiv_subset ℝ
  refine subset_tsupport _ ?_
  intro h
  apply hx
  rw [SchwartzMap.pderivCLM_apply,h]
  rfl

theorem timeTest_local {η : ℝ} {f : SpaceTest} (hf : LocalTest η f) :
    LocalTest η (timeTest f) := by
  apply Set.Subset.trans _ (test_local hf (axis 0))
  apply closure_mono
  intro x hx h
  apply hx
  simp [timeTest,h]

include he in
theorem sample_time (f : SpaceTest) (l m i : ℕ) :
    (↑(e i)⁻¹ : ℂ) • (S.HP (e i*l) * sample S e D f l m i -
      sample S e D f l m i * S.HP (e i*m)) = sample S e D (timeTest f) l m i := by
  let V := fun x => wave S (e i*l) (e i)⁻¹ x * D l m i * wave S (e i*m) (-(e i)⁻¹) x
  have h (j : ℕ) (r : ℝ) : Continuous (wave S (e i*j) r) :=
    (S.bandWave_cont (mul_nonneg (he i).le (Nat.cast_nonneg j))).comp
      (continuous_const.smul continuous_id)
  have hc : Continuous V := ((h _ _).mul continuous_const).mul (h _ _)
  have hm (x) : ‖V x‖ ≤ ‖D l m i‖ :=
    (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
      (S.bandWave_norm _ _)).trans ((norm_mul_le _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (S.bandWave_norm _ _))))
  have hd (x) : HasLineDerivAt ℝ V
      (timeAction (e i)⁻¹ (S.HP (e i*l)) (S.HP (e i*m)) (V x)) x (axis 0) := by
    have left := S.time_left (e i*l) (e i)⁻¹ x
    have right := S.time_right (e i*m) (e i)⁻¹ x
    unfold HasLineDerivAt at left right ⊢
    have hd := (left.mul_const (D l m i)).mul right
    change HasDerivAt _ ((Complex.I * (↑((e i)⁻¹) : ℂ)) •
      (S.HP (e i*l) * V x - V x * S.HP (e i*m))) _
    simp only [V,wave,JointSpectrum.bandWave,neg_smul,smul_mul_assoc,mul_smul_comm,
      mul_assoc,smul_sub,sub_eq_add_neg,zero_smul,add_zero,mul_neg,smul_add,smul_neg] at hd ⊢
    exact hd
  have hb := schwartz_ibp volume f (timeAction (e i)⁻¹ (S.HP (e i*l))
    (S.HP (e i*m))) hc hm hd
  change (Complex.I * (↑((e i)⁻¹) : ℂ)) •
    (S.HP (e i*l) * sample S e D f l m i - sample S e D f l m i * S.HP (e i*m)) =
      -sample S e D (SchwartzMap.pderivCLM ℂ (axis 0) f) l m i at hb
  have hr : sample S e D (timeTest f) l m i =
      Complex.I • sample S e D (SchwartzMap.pderivCLM ℂ (axis 0) f) l m i := by
    simp only [sample,timeTest,SchwartzMap.smul_apply,smul_eq_mul,mul_smul,integral_smul]
  rw [hr,← neg_neg (sample S e D (SchwartzMap.pderivCLM ℂ (axis 0) f) l m i),← hb,
    smul_neg,smul_smul,← mul_assoc,Complex.I_mul_I,neg_mul,one_mul,neg_smul,neg_neg]

#print axioms XuGap.NativeSchwartz.timeTest
#print axioms XuGap.NativeSchwartz.test_local
#print axioms XuGap.NativeSchwartz.timeTest_local
#print axioms XuGap.NativeSchwartz.sample_time
end XuGap.NativeSchwartz
