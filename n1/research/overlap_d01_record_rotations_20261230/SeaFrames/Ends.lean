import SeaFrames.Arrow

/-! Exact transformation at both ends of the same fundamental walk. The sign retained at one endpoint converts a rooted row into a row with a new root. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaFrames

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots SeaGeometry SeaWidths
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords
variable {n : ℕ} [NeZero n] {x y : Site n}
variable (p : Walk x y) (a : Fin 3)

omit [NeZero n] in
theorem tone_range (t i : Label n) : tone t i = -1 ∨ tone t i = 1 := by
  unfold tone
  split <;> simp

omit [NeZero n] in
theorem tone_fixed (t i : Label n) : star (tone t i) = tone t i := by
  rcases tone_range t i with e|e <;> simp [e]

omit [NeZero n] in
theorem tone_cancel (t i : Label n) : tone t i * tone t i = 1 := by
  rcases tone_range t i with e|e <;> simp [e]

theorem entry_twist (b : Fin 3) (t : Label n) (U : Config n) :
    (entry p a b (gauge (twist t) U) : ℂ) =
      tone t (x,a) * (entry p a b U : ℂ) * tone t (y,b) := by
  change adMatrix (readPath (gauge (twist t) U) p) a b =
    tone t (x,a) * adMatrix (readPath U p) a b * tone t (y,b)
  rw [endpoints, adjoint_mul, adjoint_mul, adjoint_inverse]
  simp only [Matrix.mul_apply, Matrix.star_apply, twist_entry, star_mul, tone_fixed]
  simp [Matrix.one_apply]

def flag (b : Fin 3) (U : Config n) : ℂ := arrow (entry p a b U)

theorem flag_meas (b : Fin 3) : Measurable (flag p a b) :=
  arrow_meas.comp (entry_meas p a b)

theorem flag_ae (hne : x ≠ y) (b : Fin 3) :
    ∀ᵐ U ∂linkMeasure n, flag p a b U = -1 ∨ flag p a b U = 1 := by
  filter_upwards [entry_ae p a hne b] with U hU
  exact arrow_range hU

theorem flag_twist (b : Fin 3) (t : Label n) (U : Config n) :
    flag p a b (gauge (twist t) U) = tone t (x,a) * flag p a b U * tone t (y,b) :=
  arrow_covariance (tone_range ..) (tone_range ..) (entry_twist p a b t U)

#print axioms XuGap.SeaFrames.tone_range
#print axioms XuGap.SeaFrames.tone_fixed
#print axioms XuGap.SeaFrames.tone_cancel
#print axioms XuGap.SeaFrames.entry_twist
#print axioms XuGap.SeaFrames.flag
#print axioms XuGap.SeaFrames.flag_meas
#print axioms XuGap.SeaFrames.flag_ae
#print axioms XuGap.SeaFrames.flag_twist

end XuGap.SeaFrames
