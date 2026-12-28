import XuGap.TensorDistance

/-!
# The complementary transfer estimate for the actual centered cut

The inverse Fourier transform uses the same minus sign and factor
of 2π as the shell expansion. The estimate needs one absolute moment.
-/
noncomputable section
open MeasureTheory Real Filter Topology Set
open scoped SchwartzMap InnerProductSpace
namespace XuGap

def centerMoment := ∫ x, ‖inverseKernel centerTest.test x‖ * ‖x‖

theorem centerMoment_nonneg : 0 ≤ centerMoment :=
  integral_nonneg fun _ => by positivity

theorem center_integral : ∫ x, inverseKernel centerTest.test x = 1 := by
  have h := shellShift_phase 1 centerTest.test 0
  simp only [offsetPhase,inner_zero_right,Complex.ofReal_zero,zero_mul,
    Complex.exp_zero,mul_one,smul_zero] at h
  exact h.trans (centerTest_one (by norm_num))

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]

theorem center_distance {A : Momentum → Y} {G τ : ℝ} (ht : 0 < τ)
    (r : RegularBand A) (h : ∀ x, ‖A 0 - A x‖ ≤ 4 * G * ‖x‖) :
    ‖A 0 - shellRead centerTest.test τ A‖ ≤ (8*π*centerMoment) * G / τ := by
  let f := inverseKernel centerTest.test
  have h1 : Integrable (fun x => f x • A 0) := f.integrable.smul_const _
  have hm : Integrable (fun x => ‖f x‖*‖x‖) := by
    simpa only [pow_one,mul_comm] using f.integrable_pow_mul volume 1
  have he : A 0 - shellRead centerTest.test τ A =
      ∫ x, f x • (A 0 - A (shellShift τ x)) := by
    simp_rw [smul_sub]
    rw [integral_sub h1 (r.integrable f τ),integral_smul_const,
      show (∫ x, f x) = 1 from center_integral,one_smul]
    rfl
  rw [he]
  refine (norm_integral_le_of_norm_le (hm.mul_const (8*π*G/τ)) ?_).trans ?_
  · filter_upwards with x
    rw [norm_smul]
    refine (mul_le_mul_of_nonneg_left (h _) (norm_nonneg _)).trans_eq ?_
    rw [shellShift_apply,norm_smul,norm_mul,norm_neg,norm_inv,Real.norm_of_nonneg ht.le,
      Real.norm_of_nonneg (by positivity : 0 ≤ 2*π)]
    ring
  · rw [integral_mul_const]
    unfold centerMoment f
    exact le_of_eq (by ring)

theorem shift_inverse {e : ℝ} (he : 0 < e) (n : ℕ) (M g : ℝ) :
    M*g / (shrinkingTransfer 1 n * e) = M * (2^(2*n) * g / e) := by
  rw [shrinkingTransfer,one_mul,one_div_pow,show (4 : ℝ) = 2^2 from by norm_num,← pow_mul]
  field_simp
  ring

variable {H ι L : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Group L] [TopologicalSpace L] {S : JointSpectrum H} (X : ContinuumSector S L ι)
  (i : TripleIndex → ι) {P : ℝ → H →L[ℂ] H} {o : H} (T : ShellTranslations P o)

def ShellTranslations.agrees (J : JointSpectrum H) : Prop :=
  ∀ e, 0 < e → e ≤ 1/8 → ∀ A : H →L[ℂ] H, compressed (J.cut e) A = A →
    ∀ x, T.shift e x A = J.transport x A

theorem ContinuumSector.high_transfer (w : T.agrees S) (p : TripleIndex) {e : ℝ}
    (he : 0 < e) (hu : e ≤ 1/8) (n : ℕ) :
    ‖X.tensorFamily i p e - T.innerCut (X.tensorFamily i p) e n‖ ≤
      (8*π*centerMoment) * (2^(2*n) * magnitude (X.tensorGrad i) e / e) := by
  let A := X.tensorFamily i p e
  have a := w e he hu A (X.tensor_supported i p e)
  have h0 := (a 0).trans (S.transport_zero A)
  have h (x : Momentum) : ‖T.shift e 0 A - T.shift e x A‖ ≤
      4 * magnitude (X.tensorGrad i) e * ‖x‖ := by
    rw [h0,a]
    exact X.tensor_distance i p e x
  have h1 := center_distance (mul_pos (shrinkingTransfer_pos zero_lt_one n) he)
    (T.regular e A) h
  rw [h0,shift_inverse he] at h1
  exact h1

#print axioms XuGap.centerMoment_nonneg
#print axioms XuGap.center_integral
#print axioms XuGap.center_distance
#print axioms XuGap.shift_inverse
#print axioms XuGap.ContinuumSector.high_transfer

end XuGap
