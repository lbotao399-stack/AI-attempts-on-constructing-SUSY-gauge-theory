import SeaFilter.Kernel

/-! The height measure charges neither endpoint. Its measured middle window has a uniform floor, at every positive sea stage. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaFilter

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
open SeaHopping
open SeaTranslations
variable {s : ActualU1ResidualStage} (hs : 0 < s.rho)

open scoped ENNReal

include hs

theorem height_support :
    ∀ᵐ c ∂law s, c ∈ Set.Ioo (0:ℝ) 1 := by
  rw [ae_iff]
  change law s (Set.Ioo (0:ℝ) 1)ᶜ = 0
  rw [law,Measure.smul_apply,smul_eq_mul,raw_event hs measurableSet_Ioo.compl,
    ← event_mass hs measurableSet_Ioo.compl]
  have t (U : Field s) : sea s U * inside U s.mass (Set.Ioo 0 1)ᶜ = 0 := by
    by_cases hu : sea s U = 0
    · rw [hu,zero_mul]
    have ha := sea_active s hs hu
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero ?_)
    intro c hc
    obtain ⟨hc,hw⟩ := mem_window hc
    by_cases hz : c = 0
    · rw [hz,(ends ha).1]
    by_cases ho : c = 1
    · rw [ho,(ends ha).2]
    exact (hw ⟨lt_of_le_of_ne (height_nonneg hc) (Ne.symm hz),
      lt_of_le_of_ne (height_unit ha hc) ho⟩).elim
  simp_rw [t,integral_zero,ENNReal.ofReal_zero,mul_zero]

theorem middle_mass : retained s.reference.geometry.n / 8 ≤ (law s).real middle := by
  rw [window_real hs middle_meas]
  exact interior_floor hs

theorem amplitude_pos : 0 < amplitude s := by
  refine lt_of_lt_of_le ?_ (uniform_amplitude hs)
  unfold rate
  split <;> norm_num

theorem height_total : (law s).real Set.univ = amplitude s := by
  rw [window_real hs MeasurableSet.univ,total_weight hs]

theorem hit_norm (x : Site s.reference.geometry.n) (i l : Fin 4) (a : Fin 3)
    {v : ℝ → ℂ} (hv : Measurable v) (bv : ∀ c, ‖v c‖ ≤ 1) :
    ‖hit s x i l a v‖ = ‖common s v‖ := by
  rw [← common_hit hs hv bv x i l a,norm_neg,norm_mul,coefficient_unit,one_mul]

#print axioms XuGap.SeaFilter.height_support
#print axioms XuGap.SeaFilter.middle_mass
#print axioms XuGap.SeaFilter.amplitude_pos
#print axioms XuGap.SeaFilter.height_total
#print axioms XuGap.SeaFilter.hit_norm

end XuGap.SeaFilter
