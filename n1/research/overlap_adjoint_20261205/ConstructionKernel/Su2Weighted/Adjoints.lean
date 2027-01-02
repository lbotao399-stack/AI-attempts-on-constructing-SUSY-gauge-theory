import Su2Weighted.MarkedCut

/-! Real link differentiation commutes with adjoints. Move the weight through the adjoint by reversing the sign of the exponent. -/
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

theorem reverse_trace {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {A : Matrix I J ℂ} {r : ℝ} (h : TraceBound A r) : TraceBound Aᴴ r := by
  refine ⟨(Matrix.l2_opNorm_conjTranspose A).le.trans h.1,?_⟩
  intro T
  have hh := h.2 Tᴴ
  rw [← norm_star,← Matrix.trace_conjTranspose,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose,Matrix.trace_mul_comm,Matrix.l2_opNorm_conjTranspose] at hh
  exact hh

theorem star_diff {F : ℝ → Op n} {P : Op n} (h : HasDerivAt F P 0) :
    HasDerivAt (fun t => star (F t)) (star P) 0 :=
  (starL' ℝ : Op n ≃L[ℝ] Op n).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 h

theorem star_deriv (F : ℝ → Op n) :
    deriv (fun t => star (F t)) 0 = star (deriv F 0) := by
  by_cases h : DifferentiableAt ℝ F 0
  · exact (star_diff h.hasDerivAt).deriv
  have hn : ¬ DifferentiableAt ℝ (fun t => star (F t)) 0 := by
    intro hh
    apply h
    simpa only [star_star] using (star_diff hh.hasDerivAt).differentiableAt
  rw [deriv_zero_of_not_differentiableAt h,deriv_zero_of_not_differentiableAt hn,star_zero]

theorem star_original (A : Config n → Op n) (L : List (Rotation n)) (U : Config n) :
    original L (fun V => star (A V)) U = star (original L A U) := by
  induction L generalizing U with
  | nil => rfl
  | cons d L ih =>
    rw [original,original,Measured.velocity,Measured.velocity]
    simp only [ih]
    exact star_deriv _

theorem physical_star {A : Config n → Op n} {U : Config n} {R K : ℝ} {f : Site n → ℝ}
    (h : Physical U R K (slots (-f)) (slots (-f)) A) :
    Physical U R K (slots f) (slots f) (fun V => star (A V)) := by
  constructor
  · intro d L
    simp only [star_original]
    exact star_diff (h.1 d L)
  intro L hl
  have he := h.2 L hl
  rw [slots_neg] at he
  rw [star_original,Matrix.star_eq_conjTranspose,dagger]
  exact reverse_trace he

variable [NeZero n] {t M m β : ℝ} {U : Config (n*3)} {f : Site (n*3) → ℝ}

theorem marked_adjoint (h : U ∈ closure {V | gaugeDensity β V ≠ 0})
    (hm : 0 ≤ m) (hM : m ≤ M) (ht : 0 ≤ t) (hp : t ≤ width M) (hf : Slope t f) :
    Physical U (width M) (6400000000000000 * (1+M)) (slots f) (slots f)
      (fun V => (star (lifted V m))⁻¹) ∧
    Physical U (width M) (6400000000000000 * (1+M)) (slots f) (slots f)
      (fun V => (star (charge * lifted V m))⁻¹) := by
  have he (A : Op (n*3)) : (star A)⁻¹ = star A⁻¹ := by
    rw [Matrix.star_eq_conjTranspose,Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_nonsing_inv]
  simp only [he]
  exact ⟨physical_star (marked_lift h hm hM ht hp hf.neg).2,
    physical_star (marked_majorana h hm hM ht hp hf.neg).2⟩

end XuGap.Su2Construction.Weighted
end
