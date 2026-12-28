import XuGap.InteriorMeasure

/-!
# Mass on every bounded energy interval

The same real endpoint is used in the symbol for each of the four
generators. Its square acts on the full energy interval, including
the light cone and the possible atom at the vertex.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ENNReal
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (S : JointSpectrum H)


def invariantFrequency (e : ℝ) (p : FourMomentum) :=
  momentumSymbol 0 e p ^ 2 - momentumSymbol 1 e p ^ 2 -
    momentumSymbol 2 e p ^ 2 - momentumSymbol 3 e p ^ 2

theorem invariantFrequency_bounded (e : ℝ) : BoundedSymbol (invariantFrequency e) := by
  have h (j : Fin 4) := (momentum_bounded j e).product (momentum_bounded j e)
  unfold invariantFrequency
  simp only [pow_two]
  exact (((h 0).diff (h 1)).diff (h 2)).diff (h 3)

theorem joint_mass (p : FourMomentum) :
    massPolynomial (jointVector p) = p.1^2 - ‖p.2‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  change p.1^2 - (p.2 0 ^ 2 + p.2 1 ^ 2 + p.2 2 ^ 2) = _
  simp only [Fin.sum_univ_three,Real.norm_eq_abs,sq_abs]

theorem forward_iff_le (p : FourMomentum) (hp : ‖p.2‖ ≤ p.1) (e : ℝ) :
    jointVector p ∈ forwardCut e ↔ p.1 ≤ e := by
  change 0 ≤ p.1 ∧ p.1 ≤ e ∧ 0 ≤ massPolynomial (jointVector p) ↔ _
  rw [joint_mass,and_iff_right ((norm_nonneg _).trans hp),and_iff_left
    (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) hp 2))]

theorem invariantFrequency_eval (p : FourMomentum) (hp : ‖p.2‖ ≤ p.1) (e : ℝ) :
    invariantFrequency e p =
      if p.1 ≤ e then (massPolynomial (jointVector p) : ℂ) else 0 := by
  by_cases h : p.1 ≤ e
  · simp only [invariantFrequency,momentumSymbol,if_pos (And.intro hp h),
      if_pos h,component_zero,show component 1 p = p.2 0 from component_succ 0 p,
      show component 2 p = p.2 1 from component_succ 1 p,
      show component 3 p = p.2 2 from component_succ 2 p]
    change _ = (↑(p.1^2 - (p.2 0 ^ 2 + p.2 1 ^ 2 + p.2 2 ^ 2)) : ℂ)
    push_cast
    ring
  · simp [invariantFrequency,momentumSymbol,h]

theorem JointSpectrum.invariant_mass_read (e : ℝ) (x : H) :
    (∫⁻ k in forwardCut e, ENNReal.ofReal (massPolynomial k ^ 2) ∂S.vectorMeasure x) =
      ENNReal.ofReal (‖S.read (invariantFrequency e) x‖^2) := by
  have hf : ∀ᵐ p ∂S.μ x, ‖p.2‖ ≤ p.1 := by
    rw [ae_iff]
    simpa only [not_le] using S.future x
  have hm : Measurable (fun k => ENNReal.ofReal (massPolynomial k ^ 2)) :=
    ENNReal.measurable_ofReal.comp (massPolynomial_cont.pow 2).measurable
  rw [← S.square_measure (invariantFrequency_bounded e),← lintegral_indicator
    (forwardCut_measurable e),vectorMeasure,lintegral_map
      (hm.indicator
        (forwardCut_measurable e)) jointVector.continuous.measurable]
  refine lintegral_congr_ae ?_
  filter_upwards [hf] with p hp
  simp only [indicator,invariantFrequency_eval p hp,forward_iff_le p hp]
  split <;> simp [Complex.norm_real]

theorem JointSpectrum.invariant_operator (e : ℝ) :
    S.read (invariantFrequency e) =
      S.axisMoment 0 e ^ 2 - S.axisMoment 1 e ^ 2 -
      S.axisMoment 2 e ^ 2 - S.axisMoment 3 e ^ 2 := by
  have h (j : Fin 4) := (momentum_bounded j e).product (momentum_bounded j e)
  unfold invariantFrequency axisMoment
  simp only [pow_two]
  rw [S.sub (((h 0).diff (h 1)).diff (h 2)) (h 3),
    S.sub ((h 0).diff (h 1)) (h 2),S.sub (h 0) (h 1)]
  simp only [S.mul (momentum_bounded _ _) (momentum_bounded _ _)]

#print axioms XuGap.invariantFrequency_bounded
#print axioms XuGap.joint_mass
#print axioms XuGap.forward_iff_le
#print axioms XuGap.invariantFrequency_eval
#print axioms XuGap.JointSpectrum.invariant_mass_read
#print axioms XuGap.JointSpectrum.invariant_operator

end XuGap
