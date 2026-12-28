import EuclideanPair

/-!
# The intermediate cutoff of the time-ordered Euclidean product

Both external legs are on the same finite band. The damping acts on the
intermediate energy only. No multiplication of unbounded point fields
or spectral gap is required.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits
open UniformGradient

set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5500

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {J : JointSpectrum H} {d e f : ℝ}

omit [CompleteSpace H] in
theorem cut_right (J : JointSpectrum H) (h : d ≤ e) :
    J.cut e * J.cut d = J.cut d := by
  refine Eq.trans ?_ (J.nested h)
  unfold JointSpectrum.cut
  rw [← J.mul (energySymbol_bounded _) (energySymbol_bounded _),
    ← J.mul (energySymbol_bounded _) (energySymbol_bounded _)]
  exact congrArg J.read (funext fun p => mul_comm _ _)

omit [CompleteSpace H] in
theorem euclidean_tail (J : JointSpectrum H) (x : FourMomentum) (e : ℝ) :
    ‖J.read (euclidean_wave x) - J.cut e * J.read (euclidean_wave x) * J.cut e‖ ≤
      Real.exp (-|x.1| * e) := by
  have a := energySymbol_bounded e
  have b := euclidean_bounded x
  unfold JointSpectrum.cut
  rw [← J.mul a b,← J.mul (a.product b) a,← J.sub b ((a.product b).product a)]
  apply J.cost (b.diff ((a.product b).product a))
  intro p
  by_cases h : p.1 ≤ e
  · simp only [energySymbol,if_pos h,one_mul,mul_one,sub_self,norm_zero,Real.exp_nonneg]
  simp only [energySymbol,if_neg h,zero_mul,sub_zero,euclidean_wave,norm_mul,
    translationWave_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
    ((le_of_not_ge h).trans (le_max_left _ _)) (neg_nonpos.mpr (abs_nonneg _)))

def middle_product (J : JointSpectrum H) (A : ℝ → H →L[ℂ] H)
    (x : FourMomentum) (d e : ℝ) :=
  J.cut d * A e * J.read (euclidean_wave x) * A e * J.cut d

omit [CompleteSpace H] in
theorem middle_difference (A : ℝ → H →L[ℂ] H) (x : FourMomentum)
    (h : ∀ {a b}, a ≤ b → J.cut a * A b * J.cut a = A a)
    (hd : d ≤ e) (he : e ≤ f) :
    middle_product J A x d f - middle_product J A x d e =
      J.cut d * A f * (J.read (euclidean_wave x) -
        J.cut e * J.read (euclidean_wave x) * J.cut e) * A f * J.cut d := by
  unfold middle_product
  rw [← h he,mul_sub,sub_mul,sub_mul]
  have g : J.cut d * (J.cut e * A f * J.cut e) = J.cut d * A f * J.cut e := by
    rw [← mul_assoc,← mul_assoc,J.nested hd]
  have k : J.cut e * A f * J.cut e * J.cut d = J.cut e * A f * J.cut d := by
    rw [mul_assoc,cut_right J hd]
  rw [g,mul_assoc _ (J.cut e * A f * J.cut e) (J.cut d),k]
  simp only [mul_assoc]

omit [CompleteSpace H] in
theorem middle_bound (A : ℝ → H →L[ℂ] H) (x : FourMomentum)
    (h : ∀ {a b}, a ≤ b → J.cut a * A b * J.cut a = A a)
    (hd : d ≤ e) (he : e ≤ f) :
    ‖middle_product J A x d f - middle_product J A x d e‖ ≤ ‖A f‖^2 * Real.exp (-|x.1| * e) := by
  rw [middle_difference A x h hd he]
  have h1 := (J.cut_band d).contraction
  have h2 := euclidean_tail J x e
  have aux (B C : H →L[ℂ] H) {u v : ℝ} (hb : ‖B‖ ≤ u) (hc : ‖C‖ ≤ v) :
      ‖B*C‖ ≤ u*v :=
    (norm_mul_le B C).trans (mul_le_mul hb hc (norm_nonneg _) ((norm_nonneg _).trans hb))
  exact (aux _ _ (aux _ _ (aux _ _ (aux _ _ h1 le_rfl) h2) le_rfl) h1).trans_eq (by ring)

#print axioms XuGap.EnergyUnits.cut_right
#print axioms XuGap.EnergyUnits.euclidean_tail
#print axioms XuGap.EnergyUnits.middle_difference
#print axioms XuGap.EnergyUnits.middle_bound
end EnergyUnits
end XuGap
