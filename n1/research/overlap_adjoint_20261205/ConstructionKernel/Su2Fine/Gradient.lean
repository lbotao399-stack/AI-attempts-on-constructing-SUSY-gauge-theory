import Su2Fine.Energy

/-! Full Wilson finite-difference energy, including all links that cross cells. Its control is a quadratic inequality on every spinor. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Fine
open XuGap.Su2Construction.Block
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01
open ActualU1WilsonFrameU01 ActualU1AdmittedPolarityU01 ActualU1WilsonGapAlgebraU01
open ActualU1BlockShiftU01 ActualU1PolaritySpectralU01
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

variable {n l : ℕ}

variable [NeZero n] {β : ℝ} {U : Config n}

def gradient (U : Config n) (v : Test (Slot n)) :=
  ∑ μ, len (((1 : Op n) - shift U μ) *ᵥ v)^2

theorem inc_sum (W : WilsonFrame (Slot n)) (μ : Fin 4) :
    W.inc μ + star (W.inc μ) =
      star (1-W.T μ) * (1-W.T μ) := by
  rw [W.star_inc,WilsonFrame.inc,W.lap_factor]
  module

theorem wilson_form (U : Config n) (v : Test (Slot n)) :
    2 * form ((actualWilsonFrame U).H0) v =
      gradient U v - 2 * len v^2 := by
  let W := actualWilsonFrame U
  have he : W.H0 + star W.H0 =
      (∑ μ, star (1-W.T μ) * (1-W.T μ)) - (1 + 1) := by
    rw [WilsonFrame.H0,star_add,star_neg,star_one,star_sum]
    simp_rw [← inc_sum W]
    rw [Finset.sum_add_distrib]
    abel
  have ht := congrArg (fun A => form A v) he
  dsimp only at ht
  rw [form_add,form_adjoint,form_sub,form_add,form_one] at ht
  simp only [Fin.sum_univ_four,form_add,Matrix.star_eq_conjTranspose,form_gram] at ht
  rw [two_mul,gradient,Fin.sum_univ_four,two_mul]
  exact ht

theorem gradient_upper (h : U ∈ closure {V | gaugeDensity β V ≠ 0}) (v : Test (Slot n)) :
    gradient U v ≤ 293/500 * len v^2 + 16 * len v * len (overlap U *ᵥ v) := by
  let A := (actualWilsonFrame U).H0 + (4:ℂ) • (1:Op n) - (8:ℂ) • overlap U
  have hb : form A v ≤ len v * (3293/1000 * len v) :=
    (form_upper A v).trans (mul_le_mul_of_nonneg_left
      ((column_bound A v).trans (mul_le_mul_of_nonneg_right (shifted_overlap h)
        (len_nonneg _))) (len_nonneg _))
  dsimp only [A] at hb
  rw [form_sub,form_add,← Complex.ofReal_ofNat,form_scale,
    ← Complex.ofReal_ofNat,form_scale,form_one] at hb
  linarith [wilson_form U v,form_upper (overlap U) v]

end XuGap.Su2Construction.Fine
end
