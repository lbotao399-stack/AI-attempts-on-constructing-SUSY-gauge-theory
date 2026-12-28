import D4Bridge.RapidWave

/-!
# Testing a coherent polynomially bounded array

The hypotheses involve no Schwartz functions. We test after fixing the
whole array and its growth order, with exactly the same two outer cuts.
-/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open ActualUltraPreHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (S : JointSpectrum H)
    (e : ℕ → ℝ) (D : ℕ → ℕ → ℕ → H →L[ℂ] H)

/-- Restrictions in both indices, with a single growth constant. -/
def Raw (C : ℝ) (p : ℕ) : Prop :=
  (∀ {l n : ℕ}, l ≤ n → ∀ m i, S.cut (e i*l) * D n m i = D l m i) ∧
  (∀ (l : ℕ) {m k : ℕ}, m ≤ k → ∀ i, D l k i * S.cut (e i*m) = D l m i) ∧
  ∀ (l m i : ℕ), ‖D l m i‖ ≤ C * (1+(l:ℝ)+m)^p

def sample (f : SpaceTest) (l m i : ℕ) : H →L[ℂ] H :=
  ∫ x, f x • (wave S (e i*l) (e i)⁻¹ x * D l m i * wave S (e i*m) (-(e i)⁻¹) x)

variable {C : ℝ} {p : ℕ} (he : ∀ i, 0 < e i) (hD : Raw S e D C p)

private theorem op_bound (l m i : ℕ) (x : Momentum) :
    ‖wave S (e i*l) (e i)⁻¹ x * D l m i * wave S (e i*m) (-(e i)⁻¹) x‖ ≤ ‖D l m i‖ :=
  (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
    (S.bandWave_norm _ _)).trans ((norm_mul_le _ _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (S.bandWave_norm _ _))))

include he in
theorem op_integrable (f : SpaceTest) (l m i : ℕ) :
    Integrable (fun x => f x • (wave S (e i*l) (e i)⁻¹ x * D l m i *
      wave S (e i*m) (-(e i)⁻¹) x)) volume := by
  have h (j : ℕ) (r : ℝ) : Continuous (wave S (e i*j) r) :=
    (S.bandWave_cont (mul_nonneg (he i).le (Nat.cast_nonneg j))).comp
      (continuous_const.smul continuous_id)
  exact smear_integrable volume f (((h _ _).mul continuous_const).mul (h _ _))
    (op_bound S e D l m i)

include hD in
theorem sample_size (f : SpaceTest) (l m : ℕ) :
    ∃ M : ℝ, ∀ i, ‖sample S e D f l m i‖ ≤ M := by
  refine ⟨(∫ x, ‖f x‖) * (C * (1+(l:ℝ)+m)^p),fun i => ?_⟩
  exact convolution_L1 volume f f.integrable
    (fun x => (op_bound S e D l m i x).trans (hD.2.2 l m i))

include he hD in
theorem sample_left (f : SpaceTest) {l n : ℕ} (h : l ≤ n) (m i : ℕ) :
    S.cut (e i*l) * sample S e D f n m i = sample S e D f l m i := by
  unfold sample
  rw [← integral_const_mul_of_integrable (op_integrable S e D he f n m i)]
  have hc := S.nested (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) (he i).le)
  apply integral_congr_ae
  filter_upwards with x
  simp only [wave,mul_smul_comm,← mul_assoc,← (S.U_cut _ _).eq]
  rw [mul_assoc _ (S.cut (e i*l)),hc, mul_assoc _ (S.cut (e i*l)),hD.1 h m i,
    mul_assoc _ (S.cut (e i*l)),hD.1 le_rfl m i]

include he hD in
theorem sample_right (f : SpaceTest) (l : ℕ) {m k : ℕ} (h : m ≤ k) (i : ℕ) :
    sample S e D f l k i * S.cut (e i*m) = sample S e D f l m i := by
  unfold sample
  rw [← integral_mul_const_of_integrable (op_integrable S e D he f l k i)]
  have hc := S.larger _ _ (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) (he i).le)
  apply integral_congr_ae
  filter_upwards with x
  simp only [wave,smul_mul_assoc,mul_assoc,hc]
  simp only [(S.U_cut _ _).eq]
  rw [← mul_assoc (D l k i),hD.2.1 l h i,← mul_assoc (D l m i),hD.2.1 l le_rfl i]

include he in
theorem sample_window (f : SpaceTest) (j k i : ℕ) :
    screen S (e i) j * sample S e D f (j+2) (k+2) i * screen S (e i) k =
      ∫ x, f x • windowWave S (e i) j k (D (j+2) (k+2) i) x := by
  have hint := op_integrable S e D he f (j+2) (k+2) i
  unfold sample
  rw [← integral_const_mul_of_integrable hint,
    ← integral_mul_const_of_integrable (hint.const_mul (screen S (e i) j))]
  simp only [windowWave,smul_mul_assoc,mul_smul_comm,mul_assoc]

#print axioms XuGap.NativeSchwartz.Raw
#print axioms XuGap.NativeSchwartz.sample
#print axioms XuGap.NativeSchwartz.op_integrable
#print axioms XuGap.NativeSchwartz.sample_size
#print axioms XuGap.NativeSchwartz.sample_left
#print axioms XuGap.NativeSchwartz.sample_right
#print axioms XuGap.NativeSchwartz.sample_window
end XuGap.NativeSchwartz
