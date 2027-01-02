import Su2Weighted.Cell
import Su2Weighted.Dirac

/-! A quantitative stability margin for every mass in a compact interval including zero, with the genuine two averaging terms. -/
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

theorem radius {M t : ℝ} (hM : 0 ≤ M) (ht : 0 ≤ t)
    (h : t ≤ 1/(100000000000*(1+M))) : t ≤ 1/16384 ∧ (1+M)*t ≤ 1/100000000000 := by
  rw [le_div_iff₀ (by positivity)] at h
  constructor <;> nlinarith

variable [NeZero n] {m M t β : ℝ} {U : Config (n*3)} {f : Site (n*3) → ℝ}

theorem average_bound (U : Config (n*3)) (ht : 0 ≤ t) (h : t ≤ 1/16384) (hf : Slope t f) :
    ‖weight (slots (coarse f)) (slots f) (average U)‖ ≤ 2 ∧
    ‖weight (slots f) (slots (coarse f)) (average U)ᵀ‖ ≤ 2 := by
  constructor
  · linarith [add_norm (weight (slots (coarse f)) (slots f) (average U)) (average U),
      front_change U ht (by linarith) hf,unit_average U]
  rw [← average_transpose]
  have hh := add_norm (weight (slots f) (slots (coarse f)) (average U)ᴴ) (average U)ᴴ
  rw [Matrix.l2_opNorm_conjTranspose,unit_average] at hh
  linarith [back_change U ht (by linarith) hf]

theorem projection_change (U : Config (n*3)) (ht : 0 ≤ t)
    (h : t ≤ 1/16384) (hf : Slope t f) :
    ‖weight (slots f) (slots f) ((average U)ᴴ * average U) - (average U)ᴴ * average U‖ ≤ 48*t := by
  rw [compose _ (slots (coarse f))]
  apply (product_change _ _ _ _).trans
  rw [Matrix.l2_opNorm_conjTranspose,unit_average,one_mul]
  exact (add_le_add (mul_le_mul (back_change U ht (by linarith) hf) (average_bound U ht h hf).1
    (norm_nonneg _) (by positivity)) (front_change U ht (by linarith) hf)).trans_eq (by ring)

theorem lifted_change (h : U ∈ closure {V | gaugeDensity β V ≠ 0}) (hm : 0 ≤ m) (hM : m ≤ M)
    (ht : 0 ≤ t) (h₁ : t ≤ 1/(100000000000*(1+M))) (hf : Slope t f) :
    ‖weight (slots f) (slots f) (lifted U m) - lifted U m‖ ≤ 1/40000 := by
  have ⟨hp,hs⟩ := radius (hm.trans hM) ht h₁
  have hc : |1-m| ≤ 1+M := by rw [abs_le]; constructor <;> linarith
  rw [Fine.lifted,map_add,add_sub_add_comm]
  apply (norm_add_le _ _).trans
  apply (add_le_add ((weighted_massive h m ht hp hf).trans
    (mul_le_mul_of_nonneg_right hc (by positivity))) (projection_change U ht hp hf)).trans
  nlinarith [mul_nonneg (hm.trans hM) ht]

theorem near_lift (h : U ∈ closure {V | gaugeDensity β V ≠ 0}) (hm : 0 ≤ m)
    (P : Op (n*3)) (hp : ‖P-lifted U m‖ ≤ 1/20000) :
    IsUnit P ∧ IsUnit (star P) ∧ ‖P⁻¹‖ ≤ 20000 ∧ ‖(star P)⁻¹‖ ≤ 20000 := by
  apply Fine.inverse_bound P (by norm_num : (0:ℝ) < 20000)
  apply form_to_length P (by norm_num : (0:ℝ) < 20000)
  intro v
  have hh := (form_upper (lifted U m-P) v).trans
    (mul_le_mul_of_nonneg_left ((column_bound _ v).trans
      (mul_le_mul_of_nonneg_right ((norm_sub_rev _ _).le.trans hp) (len_nonneg _))) (len_nonneg _))
  rw [form_sub] at hh
  linarith [accretive h hm v]

end XuGap.Su2Construction.Weighted
end
