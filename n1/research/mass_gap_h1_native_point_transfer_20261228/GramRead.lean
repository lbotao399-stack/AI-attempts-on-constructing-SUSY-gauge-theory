import D4Bridge.RecurringRows

/-! Finite word measurements and the original ordered operator test are equivalent with the same exponent and order. The times for the scalar limits can depend on each row. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι}
variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {F : PointMultiplet Z.fields.susy V τ} {C : MultipletChart Z F} {s l : V}

variable {ω : UnitSphere₃} {x y : Spatial}

variable {d r k m : ℕ} {a b : V} {t : ℝ}
attribute [local instance] sphere_compact angularHilbert_finite poleAngles_compact

theorem rows_of_operator (C : MultipletChart Z F) (hω : ω.val 0 = 0)
    (a b p : V) (t : ℝ) (m : ℕ) (K : ℝ)
    (h : ∃ D : H →L[ℂ] H, ‖D‖ ≤ K ∧ observedKernel C hω a b p t m D) :
    finiteRowsAt Z m K (fullDifference C hω a b p t) := by
  have hf := full_difference_read C hω a b p t
  exact (recurring_rows_iff hf).mpr
    (energy_diagonal hf ((kernel_word_equivalence C hω a b p t m K).mp h))

theorem operator_of_rows (C : MultipletChart Z F) (hω : ω.val 0 = 0)
    (a b p : V) (t : ℝ) (m : ℕ) {K : ℝ} (hK : 0 ≤ K)
    (h : finiteRowsAt Z m K (fullDifference C hω a b p t)) :
    ∃ D : H →L[ℂ] H, ‖D‖ ≤ 2 * K ∧ observedKernel C hω a b p t m D := by
  have hf := full_difference_read C hω a b p t
  exact (kernel_word_equivalence C hω a b p t m _).mpr
    (diagonal_energy hf hK ((recurring_rows_iff hf).mp h))

def gramMeasurements (C : MultipletChart Z F) (out : Fin k → V)
    (coeff : OriginalCoeffIndex d r k → ℝ → ℂ) (w : V →ₗ[ℂ] SlotSpace r)
    (a b : V) : Prop :=
  ∀ ω : UnitSphere₃, ∀ hω : ω.val 0 = 0, ∃ (m : ℕ) (K δ : ℝ), 0 ≤ K ∧ 0 < δ ∧
    ∀ᶠ t in atTop, finiteRowsAt Z m (K * Real.exp (-δ*t))
      (fullDifference C hω a b (originalPolynomial out coeff w a b ω t) t)

theorem gram_iff (C : MultipletChart Z F) (out : Fin k → V)
    (coeff : OriginalCoeffIndex d r k → ℝ → ℂ) (w : V →ₗ[ℂ] SlotSpace r)
    (a b : V) :
    gramMeasurements C out coeff w a b ↔ originalWeightedTest C out coeff w a b := by
  constructor
  · intro h ω hω
    obtain ⟨m,K,δ,hK,hδ,ht⟩ := h ω hω
    refine ⟨m,2*K,δ,hδ,?_⟩
    filter_upwards [ht] with t he
    rw [mul_assoc]
    exact operator_of_rows C hω _ _ _ _ m (by positivity) he
  intro h ω hω
  obtain ⟨m,K,δ,hδ,ht⟩ := h ω hω
  refine ⟨m,max K 0,δ,le_max_right _ _,hδ,?_⟩
  filter_upwards [ht] with t he
  obtain ⟨D,hd,hy⟩ := he
  exact rows_of_operator C hω _ _ _ _ m _ ⟨D,hd.trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le),hy⟩

#print axioms XuGap.NativeSchwartz.rows_of_operator
#print axioms XuGap.NativeSchwartz.operator_of_rows
#print axioms XuGap.NativeSchwartz.gramMeasurements
#print axioms XuGap.NativeSchwartz.gram_iff
end XuGap.NativeSchwartz
