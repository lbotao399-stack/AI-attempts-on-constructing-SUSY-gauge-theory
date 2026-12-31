import SeaMeasured.Stretch

/-! An explicit number of segments fits and has four powers left after paying the distant price. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaMeasured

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
open SeaIsotropy
open SeaChiral
variable {X H L G n c C a b k D M T : ℝ}
def cuts (X a : ℝ) := ⌈400 * (-Real.log a) / Real.log X⌉₊

def gapSize (X : ℝ) : ℝ := (⌈X^5⌉₊ : ℝ)

def distance (X : ℝ) : ℝ := (⌈X^7⌉₊ : ℝ)

theorem discount (hx : 1 < X) (ha : 0 < a) (hu : a ≤ 1) :
    (X ^ (-(1:ℝ)/32)) ^ (cuts X a) ≤ a^12 := by
  have q := (div_le_iff₀ (Real.log_pos hx)).mp
    (show 400 * (-Real.log a) / Real.log X ≤ (cuts X a:ℝ) from Nat.le_ceil _)
  rw [Real.rpow_def_of_pos (zero_lt_one.trans hx),← Real.exp_nat_mul,
    ← Real.exp_log (pow_pos ha 12),Real.log_pow,Real.exp_le_exp]
  push_cast
  linarith only [q,Real.log_nonpos ha.le hu]

theorem fit (hx : 1 ≤ X) (hlog : 1 ≤ Real.log X) (ha : 0 < a) (hu : a ≤ 1)
    (late : 1000*(400 * (-Real.log a) + 1) < X^2)
    (hm : M ≤ 400 * gapSize X) :
    (cuts X a:ℝ) ≤ X^2 ∧ (cuts X a:ℝ) * M < distance X := by
  have p := zero_lt_one.trans_le hx
  have q := zero_lt_one.trans_le hlog
  have h : 0 ≤ 400 * (-Real.log a) := mul_nonneg (by norm_num)
    (neg_nonneg.mpr (Real.log_nonpos ha.le hu))
  have b : (cuts X a:ℝ) < 400 * (-Real.log a) + 1 :=
    (Nat.ceil_lt_add_one (div_nonneg h q.le)).trans_le
      (add_le_add (div_le_self h hlog) le_rfl)
  have v : 1000 * (cuts X a:ℝ) < X^2 := by linarith only [b,late]
  have u : gapSize X ≤ 2 * X^5 := by
    unfold gapSize
    linarith only [Nat.ceil_lt_add_one (pow_nonneg p.le 5),one_le_pow₀ (n:=5) hx]
  refine ⟨by linarith only [v,Nat.cast_nonneg (α:=ℝ) (cuts X a)],?_⟩
  apply lt_of_lt_of_le _ (Nat.le_ceil (X^7))
  have e := mul_le_mul_of_nonneg_left (show M ≤ 1000 * X^5 by
    linarith only [hm,u,pow_pos p 5]) (Nat.cast_nonneg (α:=ℝ) (cuts X a))
  linarith only [e,mul_lt_mul_of_pos_right v (pow_pos p 5)]

#print axioms XuGap.SeaMeasured.cuts
#print axioms XuGap.SeaMeasured.gapSize
#print axioms XuGap.SeaMeasured.distance
#print axioms XuGap.SeaMeasured.discount
#print axioms XuGap.SeaMeasured.fit

end XuGap.SeaMeasured
