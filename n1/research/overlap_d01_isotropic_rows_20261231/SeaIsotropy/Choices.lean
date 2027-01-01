import SeaIsotropy.Closed

/-! The second row can be chosen separately on each observed height. Its constraint only sees the projected components. -/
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
variable {n : ℕ} [NeZero n]
variable (r : FixedRegulator) (t : ℝ) (f : Row r.geometry.n) (U : r.gaugeConfig)

structure Choice {n : ℕ} [NeZero n] (U : Config n) (t : ℝ) where
  right : ℝ → Row n
  lo : ℝ → ℝ
  hi : ℝ → ℝ
  left_mem : ∀ c ∈ spectrumRows U, lo c ∈ Set.Icc 0 t
  right_mem : ∀ c ∈ spectrumRows U, hi c ∈ Set.Icc 0 t
  size : ∑ c ∈ spectrumRows U, component U (dual (right c)) c ^ 2 ≤ 1

def change (p : Choice U t) :=
  ∑ c ∈ spectrumRows U, ‖value r f (p.right c) U (p.hi c) c -
    value r f (p.right c) U (p.lo c) c‖

theorem change_nn (p : Choice U t) : 0 ≤ change r t f U p :=
  Finset.sum_nonneg (fun _ _ => norm_nonneg _)

def one_row {t : ℝ} {U : Config n} (k : Row n) (hk : ‖col k‖ ≤ 1) {x y : ℝ}
    (hx : x ∈ Set.Icc 0 t) (hy : y ∈ Set.Icc 0 t) : Choice U t where
  right := fun _ => k
  lo := fun _ => x
  hi := fun _ => y
  left_mem := fun _ _ => hx
  right_mem := fun _ _ => hy
  size := by
    simp only [SeaLocal.component,SeaRows.parseval,dual_norm]
    nlinarith [norm_nonneg (col k)]

#print axioms XuGap.SeaIsotropy.Choice
#print axioms XuGap.SeaIsotropy.change
#print axioms XuGap.SeaIsotropy.change_nn
#print axioms XuGap.SeaIsotropy.one_row

end XuGap.SeaIsotropy
