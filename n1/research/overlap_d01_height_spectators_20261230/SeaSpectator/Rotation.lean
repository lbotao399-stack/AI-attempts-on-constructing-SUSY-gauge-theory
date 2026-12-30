import SeaSpectator.Stability

/-! One global phase suffices for norm stability. Per-field absolute values are never inserted into the observation. -/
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

def align (s : ActualU1ResidualStage) (f w : Family s) (q : Spectator s) : Spectator s :=
  fun p => phase (value s f w q) * q p

variable {q : Spectator s}

theorem align_meas (f w : Family s) (hq : Measurable q) :
    Measurable (align s f w q) := measurable_const.mul hq

theorem align_bounded (f w : Family s) (hb : boundedOn s 1 q) :
    boundedOn s 1 (align s f w q) := by
  intro U hu c hc
  rw [align,norm_mul,phase_norm,one_mul]
  exact hb U hu c hc

theorem align_value (f w : Family s) (q : Spectator s) :
    value s f w (align s f w q) = (‖value s f w q‖:ℂ) := by
  have h : observed s f w (align s f w q) =
      fun U => phase (value s f w q) * observed s f w q U := by
    funext U
    simp only [observed,packet,align,mul_assoc,Finset.mul_sum]
  conv_lhs =>
    rw [value,h,integral_const_mul,mul_div_assoc]
  exact phase_read _

include hs in
theorem radial (hf : Controlled s f A) (hw : Controlled s w B)
    (hq : Measurable q) (hb : boundedOn s 1 q) :
    (∫ U, mismatch s f w (align s f w q) U ∂links s) / s.Z.re =
      2 * (readTV s f w - ‖value s f w q‖) := by
  rw [stability hs hf hw (align_meas f w hq) (align_bounded f w hb),align_value,
    Complex.ofReal_re]

include hs in
theorem radial_iff (hf : Controlled s f A) (hw : Controlled s w B)
    (hq : Measurable q) (hb : boundedOn s 1 q) :
    ‖value s f w q‖ = readTV s f w ↔
      ∀ᵐ U ∂links s, ∀ c ∈ support s U, chargeAt s f w U c ≠ 0 →
        phase (value s f w q) * q (U,c) = phase (chargeAt s f w U c) := by
  have he := equality hs hf hw (align_meas f w hq) (align_bounded f w hb)
  rw [align_value,Complex.ofReal_re] at he
  rw [he]
  apply eventually_congr
  filter_upwards with U
  exact forall_congr' (fun c => forall_congr' (fun hc => by
    simp [align,maximizing,witness,coefficient,hc]))

#print axioms XuGap.SeaSpectator.align
#print axioms XuGap.SeaSpectator.align_meas
#print axioms XuGap.SeaSpectator.align_bounded
#print axioms XuGap.SeaSpectator.align_value
#print axioms XuGap.SeaSpectator.radial
#print axioms XuGap.SeaSpectator.radial_iff

end XuGap.SeaSpectator
