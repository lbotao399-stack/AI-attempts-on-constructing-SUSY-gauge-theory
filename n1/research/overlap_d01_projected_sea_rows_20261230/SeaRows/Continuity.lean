import SeaRows.ChiralRow
import XuGap.ActualU1SourceWellDefinedU01
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Semicontinuous
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-! Local continuity on active gauge fields uses the admitted polarity extension. No regularity of individual eigenvectors is required. -/
noncomputable section
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaRows

set_option maxHeartbeats 1000000

open ActualFiniteSU2OverlapU01 ActualU2GWAlgebra ActualU2GaugeMass
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01

variable {n : ℕ} [NeZero n]
variable {β m : ℝ} {U : Config n} (h : Active β U m)

open Filter MeasureTheory ActualU1GaugeContinuityU01 ActualU1SourceWellDefinedU01
  ActualU1AdmittedPolarityU01
open scoped Topology

include h in
theorem overlap_at : ContinuousAt (overlap (n:=n)) U := by
  let P := fun V : Config n => (1/2:ℂ) • (1 + chir * polarityExtension (wilsonH V))
  have hp : Continuous P := continuous_const.smul
    (continuous_const.add (continuous_const.mul (polarityExtension_continuous.comp wilsonH_continuous)))
  have he : P =ᶠ[𝓝 U] overlap := by
    filter_upwards [(gaugeDensity_continuous β).continuousAt.eventually_ne h.1] with V hv
    unfold P overlap
    rw [polarityExtension_eq_actual β V (actual_slack_admitted β V hv)]
  exact hp.continuousAt.congr he

include h in
theorem energy_at : ContinuousAt (inverseEnergy (n:=n)) U :=
  (overlap_at h).star.mul (overlap_at h)

include h in
theorem mass_at : ContinuousAt (fun V => massive V m) U :=
  continuousAt_const.add (continuousAt_const.smul (overlap_at h))

include h in
theorem raw_at : ContinuousAt (fun V => raw V m) U := by
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp
    (massive_positive_isUnit β U h.1 m h.2.1)
  have hi : ContinuousAt Ring.inverse (massive U m).det := by
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ (isUnit_iff_ne_zero.mp hd)
  exact (continuousAt_matrix_inv _ hi).comp (f:=fun V => massive V m) (mass_at h)

include h in
theorem center_at : ContinuousAt (fun V => center V m) U :=
  (raw_at h).mul (continuousAt_const.sub (overlap_at h))

omit [NeZero n] in
theorem line_at {A : Config n → Op n} {f g : Config n → Row n}
    (ha : ContinuousAt A U) (hf : ContinuousAt f U) (hg : ContinuousAt g U) :
    ContinuousAt (fun V => line (A V) (f V) (g V)) U := by
  simp only [line,Matrix.mulVec,dotProduct]
  have ht : ContinuousAt (fun V => A V * -charge) U := ha.mul continuousAt_const
  unfold ContinuousAt
  apply tendsto_finset_sum
  intro i _
  apply ((continuous_apply i).continuousAt.comp hf).mul
  apply tendsto_finset_sum
  intro j _
  exact ((continuous_apply j).continuousAt.comp
    ((continuous_apply i).continuousAt.comp ht)).mul ((continuous_apply j).continuousAt.comp hg)

include h in
theorem power_at {f : Config n → Row n} (hf : ContinuousAt f U) :
    ContinuousAt (fun V => power V m (f V)) U := by
  have e (V : Config n) :
      power V m (f V) = (line (center V m * charge) (f V) (star (f V))).re := by
    have id : charge * (-charge : Op n) = 1 := by
      rw [mul_neg,charge_square,neg_neg]
    rw [power,line_inner,mate,← apply_mul,mul_assoc,id,mul_one]
    rfl
  simp only [e]
  exact Complex.continuous_re.continuousAt.comp
    (line_at ((center_at h).mul continuousAt_const) hf hf.star)

omit [NeZero n] in
theorem col_continuous : Continuous (col (n:=n)) := by
  exact (PiLp.continuous_equiv_symm 2 _)

#print axioms XuGap.SeaRows.overlap_at
#print axioms XuGap.SeaRows.energy_at
#print axioms XuGap.SeaRows.mass_at
#print axioms XuGap.SeaRows.raw_at
#print axioms XuGap.SeaRows.center_at
#print axioms XuGap.SeaRows.line_at
#print axioms XuGap.SeaRows.power_at
#print axioms XuGap.SeaRows.col_continuous

end XuGap.SeaRows
