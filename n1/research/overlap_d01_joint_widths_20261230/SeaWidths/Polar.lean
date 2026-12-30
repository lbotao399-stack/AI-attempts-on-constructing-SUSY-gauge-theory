import SeaWidths.Dominated

/-! Extension of SeaRoots.Distribute, Signed and Scaling to bounded measurable rows. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaWidths

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots SeaGeometry
variable {s : ActualU1ResidualStage} (hs : 0 < s.rho)
variable {f w v : Family s}
variable {A B C : ℝ}

include hs in
theorem add_fst (hf : Controlled s f A) (hw : Controlled s w B)
    (hv : Controlled s v C) : mixed s (f+w) v = mixed s f v + mixed s w v := by
  have e : weight s (f+w) v = fun U => weight s f v U + weight s w v U := by
    ext1 U
    simp only [weight,Pi.add_apply,pairing,add_dotProduct,mul_add]
  rw [mixed,e,integral_add (weight_bound hs hf hv) (weight_bound hs hw hv),add_div]
  rfl

include hs in
theorem add_snd (hf : Controlled s f A) (hw : Controlled s w B)
    (hv : Controlled s v C) : mixed s f (w+v) = mixed s f w + mixed s f v := by
  have e : weight s f (w+v) = fun U => weight s f w U + weight s f v U := by
    ext1 U
    simp only [weight,Pi.add_apply,pairing,star_add,Matrix.mulVec_add,dotProduct_add,mul_add]
  rw [mixed,e,integral_add (weight_bound hs hf hw) (weight_bound hs hf hv),add_div]
  rfl

include hs in
theorem controlled_diag (hf : Controlled s f A) :
    (mixed s f f).re = budget s f := by
  have hz : (s.Z.re : ℂ) = s.Z := by
    exact Complex.ext rfl (by rw [Complex.ofReal_im,stage_real])
  unfold mixed budget bracket
  have hi : (∫ U, (weight s f f U).re ∂links s) = (∫ U, weight s f f U ∂links s).re :=
    integral_re (weight_bound hs hf hf)
  conv_lhs => rw [← hz,Complex.div_ofReal_re,← hi]
  congr 1
  apply integral_congr_ae
  filter_upwards with U
  rw [weight,Complex.re_ofReal_mul,price_pair]

include hs in
theorem controlled_scale (z : ℂ) (hf : Controlled s f A) :
    budget s (z • f) = ‖z‖ ^ 2 * budget s f := by
  rw [← controlled_diag hs (control_scale hf z),← controlled_diag hs hf,mixed_scale,
    Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.re_ofReal_mul]

#print axioms XuGap.SeaWidths.add_fst
#print axioms XuGap.SeaWidths.add_snd
#print axioms XuGap.SeaWidths.controlled_diag
#print axioms XuGap.SeaWidths.controlled_scale

end XuGap.SeaWidths
