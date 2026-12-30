import SeaHopping.Projection

/-! The joint signed reading factors on products, including tests of the exact height. The coefficient comes from the open holonomy. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaHopping

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaWidths SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
variable {s : ActualU1ResidualStage} (hs : 0 < s.rho)
open SeaEndpoint
variable {x y : Site s.reference.geometry.n} (p : Walk x y) (i l : Fin 4) (a b : Fin 3)

theorem held_multiplier (f w : Family s) (r : SU2 → ℝ) (v : ℝ → ℂ) (u : SU2) :
    value s f w (hold s (fun z => (r z.1 : ℂ) * v z.2) u) =
      (r u : ℂ) * value s f w (fun P => v P.2) := by
  unfold value observed SeaSpectator.packet hold
  simp only [mul_assoc,← Finset.mul_sum,integral_const_mul,mul_div_assoc]

include hs in
theorem product_test (hne : x ≠ y)
    {r : SU2 → ℝ} (hr : Measurable r) (br : ∀ u, |r u| ≤ 1)
    {v : ℝ → ℂ} (hv : Measurable v) (bv : ∀ c, ‖v c‖ ≤ 1) :
    value s (readRow s (y,i,b)) (pairedFamily s (readRow s (x,l,a)))
        (fun P => (r (readPath P.1 p) : ℂ) * v P.2) =
      (↑(∫ u, channel a b u * r u ∂gaugeHaar) : ℂ) *
        value s (transport p i a) (pairedFamily s (readRow s (x,l,a))) (fun P => v P.2) := by
  let φ : Test := fun z => (r z.1 : ℂ) * v z.2
  have mh : Measurable φ :=
    (Complex.continuous_ofReal.measurable.comp (hr.comp measurable_fst)).mul (hv.comp measurable_snd)
  have bh (z) : ‖φ z‖ ≤ 1 := by
    rw [show φ z = (r z.1 : ℂ) * v z.2 from rfl,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_one₀ (br _) (norm_nonneg _) (bv _)
  change value _ _ _ (φ ∘ jointReport p) = _
  rw [raw_reduction hs p i l a b hne mh bh,← integral_complex_ofReal,← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with u
  unfold φ
  rw [held_multiplier,Complex.ofReal_mul,mul_assoc]

include hs in
theorem bit_product (hne : x ≠ y)
    {v : ℝ → ℂ} (hv : Measurable v) (bv : ∀ c, ‖v c‖ ≤ 1) :
    value s (readRow s (y,i,b)) (pairedFamily s (readRow s (x,l,a)))
        (fun P => signTag p a b P * v P.2) =
      value s (transport p i a) (pairedFamily s (readRow s (x,l,a))) (fun P => v P.2) / 2 := by
  have e := product_test hs p i l a b hne (side_meas a b) (side_bound a b) hv bv
  have hh : (∫ u, |channel a b u| ∂gaugeHaar) = 1/2 := abs_moment a b
  simp only [side_eq,hh,Complex.ofReal_div,Complex.ofReal_one,
    Complex.ofReal_ofNat] at e
  have he : signTag (s:=s) p a b = fun P => (side a b (readPath P.1 p) : ℂ) := by
    funext P
    simp [signTag,entry,side,channel,apply_ite Complex.ofReal]
  rw [he]
  exact e.trans (by ring)

#print axioms XuGap.SeaHopping.held_multiplier
#print axioms XuGap.SeaHopping.product_test
#print axioms XuGap.SeaHopping.bit_product

end XuGap.SeaHopping
