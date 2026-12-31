import XuGap.ChargeBounds
import XuGap.TimelikeEven

/-!
# Kernel of the invariant mass operator on an energy band
-/

noncomputable section

open MeasureTheory Real Filter Topology

open scoped SchwartzMap FourierTransform ContDiff ENat InnerProductSpace

namespace XuGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable {D : Submodule ℂ H}

def massOperator (S : Superalgebra D) :=
  S.P 0 ^ 2 - (S.P 1 ^ 2 + S.P 2 ^ 2 + S.P 3 ^ 2)

def massPolynomial (k : Momentum) := (k 0)^2 - ((k 1)^2 + (k 2)^2 + (k 3)^2)

def forwardCut (E : ℝ) : Set Momentum :=
  {k | 0 ≤ k 0 ∧ k 0 ≤ E ∧ 0 ≤ massPolynomial k}

theorem massPolynomial_cont : Continuous massPolynomial := by
  unfold massPolynomial
  fun_prop

theorem forwardCut_measurable (E : ℝ) : MeasurableSet (forwardCut E) := by
  unfold forwardCut
  simp only [Set.setOf_and]
  exact (isClosed_le continuous_const (by fun_prop)).measurableSet.inter
    ((isClosed_le (by fun_prop) continuous_const).measurableSet.inter
      (isClosed_le continuous_const massPolynomial_cont).measurableSet)

theorem timelike_mass_iff (μ : Measure Momentum) (E : ℝ) :
    μ (timelikeCut E) = 0 ↔
      (∫⁻ k in forwardCut E, ENNReal.ofReal (massPolynomial k ^ 2) ∂μ) = 0 := by
  rw [setLIntegral_eq_zero_iff (f := fun k => ENNReal.ofReal (massPolynomial k ^ 2))
    (forwardCut_measurable E)
    (ENNReal.measurable_ofReal.comp (massPolynomial_cont.pow 2).measurable)]
  constructor
  · intro h
    have ha : ∀ᵐ k ∂μ, k ∉ timelikeCut E := by simpa only [ae_iff,not_not,Set.setOf_mem_eq] using h
    filter_upwards [ha] with k hk
    rintro ⟨h0,hE,hm⟩
    have hn : ¬ 0 < massPolynomial k := fun h' => hk ⟨h0,hE,sub_pos.mp h'⟩
    rw [le_antisymm (le_of_not_gt hn) hm]
    simp
  intro ha
  apply measure_mono_null _ (ae_iff.mp ha)
  rintro k ⟨h0,hE,hk⟩ h
  have hs : 0 < massPolynomial k := sub_pos.mpr hk
  exact (ENNReal.ofReal_pos.mpr (by positivity : 0 < massPolynomial k ^ 2)).ne'
    (h ⟨h0,hE,hs.le⟩)

/-- Spectral calculus for the energy cutoff and the timelike cutoff,
with the squared norm of the mass operator on the full forward band. -/
structure JointInterior (S : Superalgebra D) {F : ℝ → H →L[ℂ] H}
    (r : EnergyCut (S.P 0) F) (P : ℝ → H →L[ℂ] H) where
  μ : H → Measure Momentum
  hermitian : ∀ E, 0 < E → ∀ x y, ⟪P E x,y⟫_ℂ = ⟪x,P E y⟫_ℂ
  idem : ∀ E, 0 < E → ∀ x, P E (P E x) = P E x
  mass : ∀ E, 0 < E → ∀ x, μ x (timelikeCut E) = ENNReal.ofReal (‖P E x‖^2)
  calculus : ∀ E (h : 0 < E) (x : H),
    (∫⁻ k in forwardCut E, ENNReal.ofReal (massPolynomial k ^ 2) ∂μ x) =
    ENNReal.ofReal (‖massOperator S (r.core h.le x)‖^2)

variable {S : Superalgebra D} {F P : ℝ → H →L[ℂ] H} {r : EnergyCut (S.P 0) F}

theorem JointInterior.kernel (a : JointInterior S r P) {E : ℝ} (he : 0 < E) (x : H) :
    P E x = 0 ↔ massOperator S (r.core he.le x) = 0 := by
  have h := timelike_mass_iff (a.μ x) E
  rw [a.mass E he,a.calculus E he,ENNReal.ofReal_eq_zero,ENNReal.ofReal_eq_zero,
    show ‖P E x‖^2 ≤ 0 ↔ P E x = 0 by
      rw [← norm_eq_zero]
      constructor
      · intro h'
        nlinarith [norm_nonneg (P E x)]
      · intro h'
        rw [h']
        norm_num] at h
  rw [h]
  generalize massOperator S (r.core he.le x) = u
  rw [← norm_eq_zero]
  constructor <;> intro h' <;> nlinarith [norm_nonneg u]

theorem mass_commute (S : Superalgebra D) {Q : Module.End ℂ D}
    (h : ∀ i, Commute (S.P i) Q) : Commute (massOperator S) Q :=
  ((h 0).pow_left 2).sub_left ((((h 1).pow_left 2).add_left
    ((h 2).pow_left 2)).add_left ((h 3).pow_left 2))

end XuGap
