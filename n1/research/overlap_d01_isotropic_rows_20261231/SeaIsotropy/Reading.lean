import SeaIsotropy.Uniform

/-! The original field-height spectator packet, with a possibly field-dependent right row and one common divisor. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaIsotropy

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
open SeaHopping
open SeaTranslations
open SeaFilter
open SeaWidths SeaGeometry
open SeaZero
open SeaRatio
open SeaMoment
open SeaLocal
variable (r : FixedRegulator) (f k : Family (bare r)) (q : Spectator (bare r))

def packetAt (m : ℝ) (U : r.gaugeConfig) :=
  tested r f (pairedFamily (bare r) k) q m U

def amount (m : ℝ) := ∫ U, packetAt r f k q m U ∂linkMeasure r.geometry.n

def reading (m : ℝ) := amount r f k q m / (SeaZero.volume r 0 : ℂ)

theorem packet_sum (m : ℝ) (U : r.gaugeConfig) :
    packetAt r f k q m U =
      ∑ c ∈ spectrumRows U, q (U,c) * value r (f U) (k U) U m c := rfl

theorem zero_reading :
    reading r f k q 0 = SeaSpectator.value (bare r) f (pairedFamily (bare r) k) q :=
  score_bare r _ _ _

theorem tuned_reading {m : ℝ} (hm : 0 < m) (hu : m ≤ 1) :
    reading r f k q m =
      ((SeaZero.volume r m / SeaZero.volume r 0 : ℝ) : ℂ) *
      SeaSpectator.value (tuned r m hm hu) f (pairedFamily (bare r) k) q := by
  have v : (SeaZero.volume r m : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (normalizer r hm hu).ne'
  rw [SeaSpectator.value,tuned_volume,Complex.ofReal_div]
  change _ = _ * (amount r f k q (tuned r m hm hu).mass / (SeaZero.volume r m : ℂ))
  rw [mass_eq,reading,div_mul_div_comm,mul_comm (SeaZero.volume r m : ℂ),mul_div_mul_right _ _ v]

theorem packet_integrable (mf : Measurable f) (hf : ∀ U, ‖col (f U)‖ ≤ 1) (mk : Measurable k) (bk : ∀ U, ‖col (k U)‖ ≤ 1)
    (mq : Measurable q) (bq : ∀ z, ‖q z‖ ≤ 1) (m : ℝ) :
    Integrable (packetAt r f k q m) (linkMeasure r.geometry.n) :=
  tested_integrable (r:=r) (f:=f) (w:=pairedFamily (bare r) k)
    (A:=1) (B:=1) ⟨mf,fun U _ => hf U⟩
    (paired_control (s:=stage r 0) (f:=k) ⟨mk,fun U _ => bk U⟩) mq bq m

#print axioms XuGap.SeaIsotropy.packetAt
#print axioms XuGap.SeaIsotropy.amount
#print axioms XuGap.SeaIsotropy.reading
#print axioms XuGap.SeaIsotropy.packet_sum
#print axioms XuGap.SeaIsotropy.zero_reading
#print axioms XuGap.SeaIsotropy.tuned_reading
#print axioms XuGap.SeaIsotropy.packet_integrable

end XuGap.SeaIsotropy
