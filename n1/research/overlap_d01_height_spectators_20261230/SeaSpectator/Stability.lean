import SeaSpectator.Mismatch

/-! The norm witness is stable in the weighted squared distance. Equality is characterized almost everywhere simultaneously over all occupied heights. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaSpectator

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots SeaGeometry SeaWidths
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
variable {s : ActualU1ResidualStage} (hs : 0 < s.rho)
variable {f w v : Family s}
variable {A B C : ℝ}

variable {q : Spectator s}

include hs in
theorem mismatch_ok (hf : Controlled s f A) (hw : Controlled s w B)
    (hq : Measurable q) (hb : boundedOn s 1 q) :
    Integrable (mismatch s f w q) (links s) := by
  have hi := observed_integrable hs hf hw hq hb
  have h : mismatch s f w q = fun U => 2 * (densityTV s f w U - (observed s f w q U).re) :=
    funext (mismatch_eq hs f w q)
  rw [h]
  exact ((density_integrable hs hf hw).sub hi.re).const_mul _

include hs in
theorem stability (hf : Controlled s f A) (hw : Controlled s w B)
    (hq : Measurable q) (hb : boundedOn s 1 q) :
    (∫ U, mismatch s f w q U ∂links s) / s.Z.re =
      2 * (readTV s f w - (value s f w q).re) := by
  have hi := observed_integrable hs hf hw hq hb
  have hr : (∫ U, (observed s f w q U).re ∂links s) =
      (∫ U, observed s f w q U ∂links s).re := integral_re hi
  have hri : Integrable (fun U => (observed s f w q U).re) (links s) := hi.re
  simp_rw [mismatch_eq hs]
  rw [integral_const_mul,integral_sub (density_integrable hs hf hw) hri,hr,
    value,Complex.div_ofReal_re,readTV,mul_div_assoc,sub_div]

include hs in
theorem equality (hf : Controlled s f A) (hw : Controlled s w B)
    (hq : Measurable q) (hb : boundedOn s 1 q) :
    (value s f w q).re = readTV s f w ↔
      ∀ᵐ U ∂links s, ∀ c ∈ support s U, chargeAt s f w U c ≠ 0 →
        q (U,c) = maximizing s f w (U,c) := by
  have hi := integral_eq_zero_iff_of_nonneg (mismatch_nonneg hs hb f w)
    (mismatch_ok hs hf hw hq hb)
  have he : (value s f w q).re = readTV s f w ↔
      (∫ U, mismatch s f w q U ∂links s) / s.Z.re = 0 := by
    rw [stability hs hf hw hq hb]
    constructor <;> intro h <;> linarith
  rw [he,div_eq_zero_iff,or_iff_left (stage_positive s hs).ne',hi]
  exact eventually_congr (Eventually.of_forall (fun U => match_iff hs hb f w U))

#print axioms XuGap.SeaSpectator.mismatch_ok
#print axioms XuGap.SeaSpectator.stability
#print axioms XuGap.SeaSpectator.equality

end XuGap.SeaSpectator
