import SeaRecords.Joint

/-! The charge read by any bounded joint spectator is an integral of the same unit direction against variation. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaRecords

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots SeaGeometry SeaWidths
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator
variable {s : ActualU1ResidualStage} (hs : 0 < s.rho)
variable {f w v : Family s}
variable {A B C : ℝ}
open scoped ENNReal

def direction (s : ActualU1ResidualStage) (f w : Family s) : Spectator s :=
  fun p => conj (maximizing s f w p)

theorem direction_norm (s : ActualU1ResidualStage) (f w : Family s) (p : Field s × ℝ) :
    ‖direction s f w p‖ = 1 := by
  rw [direction, RCLike.norm_conj, maximum_norm]

include hs in
theorem direction_meas (hf : Measurable f) (hw : Measurable w) :
    Measurable (direction s f w) :=
  Complex.continuous_conj.measurable.comp (maximum_meas hs hf hw)

theorem atoms_read (s : ActualU1ResidualStage) (f w : Family s) (q : Spectator s) (U : Field s) :
    ∫ p, q p * direction s f w p ∂atoms s f w U = observed s f w q U := by
  unfold atoms observed SeaSpectator.packet
  rw [integral_finset_sum_measure]
  · refine Finset.sum_congr rfl fun c hc => ?_
    rw [integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal (norm_nonneg _),
      Complex.real_smul]
    simp only [direction,maximizing,witness,coefficient,hc,if_true]
    rw [mul_left_comm,reverse_phase]
  · exact fun _ _ => integrable_dirac.smul_measure ENNReal.ofReal_ne_top

include hs in
theorem represent (hf : Controlled s f A) (hw : Controlled s w B)
    {q : Spectator s} (hq : Measurable q) (hb : ∀ p, ‖q p‖ ≤ 1) :
    value s f w q = ∫ p, q p * direction s f w p ∂variation s f w := by
  haveI : IsFiniteMeasure (pool s f w) :=
    ⟨by rw [pool_mass hs hf hw]; exact ENNReal.ofReal_lt_top⟩
  have hi : Integrable (fun p => q p * direction s f w p) (pool s f w) := by
    refine (integrable_const (1:ℝ)).mono' (hq.mul
      (direction_meas hs hf.meas hw.meas)).aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun p => by simpa [norm_mul,direction_norm] using hb p
  rw [variation,integral_smul_measure, pool_integral hs hf.meas hw.meas hi,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (stage_positive s hs).le),Complex.real_smul,
    Complex.ofReal_inv,value,div_eq_mul_inv,mul_comm]
  simp_rw [atoms_read]

#print axioms XuGap.SeaRecords.direction
#print axioms XuGap.SeaRecords.direction_norm
#print axioms XuGap.SeaRecords.direction_meas
#print axioms XuGap.SeaRecords.atoms_read
#print axioms XuGap.SeaRecords.represent

end XuGap.SeaRecords
