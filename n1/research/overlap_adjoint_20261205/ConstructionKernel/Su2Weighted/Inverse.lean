import Su2Weighted.Lift

/-! Exponential weights for the first inverse, the Majorana propagator, both adjoints and both directions of averaging. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Weighted
open XuGap.Su2Construction.Fine
open XuGap.Su2Construction.Block
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01
open ActualU1WilsonFrameU01 ActualU1AdmittedPolarityU01
open ActualU1BlockShiftU01 ActualU1PolaritySpectralU01
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

variable {n l : ℕ}

theorem adjoint_norm {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (f : I → ℝ) (g : J → ℝ) (A : Matrix I J ℂ) :
    ‖weight g f Aᴴ‖ = ‖weight (-f) (-g) A‖ := by
  rw [dagger,Matrix.l2_opNorm_conjTranspose]

variable [NeZero n] {m M t β : ℝ} {U : Config (n*3)} {f : Site (n*3) → ℝ}

theorem charged_inverse (P : Op n) (hp : IsUnit P) :
    (charge * P)⁻¹ = P⁻¹ * chargeᴴ ∧ ‖(charge * P)⁻¹‖ ≤ ‖P⁻¹‖ := by
  have he : (charge * P)⁻¹ = P⁻¹ * chargeᴴ := by
    apply Matrix.inv_eq_left_inv
    rw [Matrix.mul_assoc,← Matrix.mul_assoc chargeᴴ,← Matrix.star_eq_conjTranspose,charge_isometry,Matrix.one_mul,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hp)]
  refine ⟨he,?_⟩
  rw [he]
  exact (norm_mul_le _ _).trans_eq (by rw [Matrix.l2_opNorm_conjTranspose,charge_norm,mul_one])

theorem inverse_left (h : U ∈ closure {V | gaugeDensity β V ≠ 0}) (hm : 0 ≤ m) (hM : m ≤ M)
    (ht : 0 ≤ t) (h₁ : t ≤ 1/(100000000000*(1+M))) (hf : Slope t f)
    (A : Op (n*3)) (ha : A ∈ ({lifted U m, charge * lifted U m} : Set (Op (n*3)))) :
    ‖weight (slots f) (slots f) A⁻¹‖ ≤ 20000 := by
  rw [inverse _ _ (all_admitted h hm A ha).1]
  have hb := near_lift h hm _ ((lifted_change h hm hM ht h₁ hf).trans (by norm_num))
  rcases ha with rfl|ha
  · exact hb.2.2.1
  change A = charge * lifted U m at ha
  rw [ha,compose _ (slots f),charge,spin]
  exact (charged_inverse _ hb.1).2.trans hb.2.2.1

theorem physical_inverse (h : U ∈ closure {V | gaugeDensity β V ≠ 0}) (hm : 0 ≤ m) (hM : m ≤ M)
    (ht : 0 ≤ t) (h₁ : t ≤ 1/(100000000000*(1+M))) (hf : Slope t f) :
    ∀ A ∈ ({lifted U m, charge * lifted U m} : Set (Op (n*3))),
      ‖weight (slots f) (slots f) A⁻¹‖ ≤ 20000 ∧
      ‖weight (slots f) (slots f) (star A)⁻¹‖ ≤ 20000 := by
  intro A ha
  refine ⟨inverse_left h hm hM ht h₁ hf A ha,?_⟩
  rw [Matrix.star_eq_conjTranspose,← Matrix.conjTranspose_nonsing_inv,adjoint_norm]
  exact inverse_left h hm hM ht h₁ hf.neg A ha

theorem simultaneous (h : U ∈ closure {V | gaugeDensity β V ≠ 0}) (hm : 0 ≤ m) (hM : m ≤ M)
    (ht : 0 ≤ t) (h₁ : t ≤ 1/(100000000000*(1+M))) (hf : Slope t f) :
    ‖weight (slots (coarse f)) (slots f) (average U)‖ ≤ 2 ∧
    ‖weight (slots f) (slots (coarse f)) (average U)ᵀ‖ ≤ 2 ∧
    ∀ A ∈ ({lifted U m, charge * lifted U m} : Set (Op (n*3))),
      ‖weight (slots f) (slots f) A⁻¹‖ ≤ 20000 ∧
      ‖weight (slots f) (slots f) (star A)⁻¹‖ ≤ 20000 := by
  have ⟨hl,hr⟩ := average_bound U ht (radius (hm.trans hM) ht h₁).1 hf
  exact ⟨hl,hr,physical_inverse h hm hM ht h₁ hf⟩

end XuGap.Su2Construction.Weighted
end
