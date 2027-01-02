import Su2Thermal.Regulator

open Thermal
set_option maxHeartbeats 1400000
set_option maxRecDepth 4400

/-! Rectangular adaptation of n1/research/mass_gap_u01_admitted_spectral_20261228/ActualU1GaugeAdmissionU01.lean at 7b56eecdf. -/
section
namespace Thermal.ActualU1GaugeAdmissionU01
noncomputable section
open scoped Matrix BigOperators Matrix.L2OpNorm
open MeasureTheory Complex
open ActualFiniteSU2OverlapU01

def plaquetteGroup {n : Shape} (U : Config n) (x : Site n) (μ ν : Fin 4) : SU2 :=
  U (x,μ)*U (advance x μ,ν)*(U (advance x ν,μ))⁻¹*(U (x,ν))⁻¹

theorem plaquette_group_matrix {n : Shape} (U : Config n) (x : Site n) (μ ν : Fin 4) :
    fundamental (plaquetteGroup U x μ ν)=plaquette U x μ ν := by
  simp [plaquetteGroup,plaquette,fund_mul,fund_inv]

theorem actual_plaquette_admitted {n : Shape} (β : ℝ) (U : Config n)
    (h : gaugeDensity β U≠0) (x : Site n) (μ ν : Fin 4) (hμν : μ<ν) :
    ‖(1:Mat2)-plaquette U x μ ν‖<(1/120:ℝ) := by
  unfold gaugeDensity at h
  have hx := Finset.prod_ne_zero_iff.mp h x (Finset.mem_univ x)
  have hμ := Finset.prod_ne_zero_iff.mp hx μ (Finset.mem_univ μ)
  have hν := Finset.prod_ne_zero_iff.mp hμ ν (Finset.mem_univ ν)
  simp only [if_pos hμν,plaquetteWeight] at hν
  have hc : collar (plaquette U x μ ν)≠0 := right_ne_zero_of_mul hν
  rw [←plaquette_group_matrix] at hc ⊢
  exact collar_chord_lt _ hc

end
end Thermal.ActualU1GaugeAdmissionU01
end

/-! Rectangular adaptation of n1/research/mass_gap_u01_admitted_spectral_20261228/ActualU1GaugeContinuityU01.lean at 7b56eecdf. -/
section
namespace Thermal.ActualU1GaugeContinuityU01
noncomputable section
open MeasureTheory
open ActualFiniteSU2OverlapU01

theorem plaquette_continuous {n:Shape} (x:Site n) (μ ν:Fin 4) :
    Continuous (fun U:Config n=>plaquette U x μ ν) := by
  unfold plaquette
  have F (l : Link n) : Continuous (fun U:Config n=>fundamental (U l)) :=
    fundamental_continuous.comp (continuous_apply l)
  exact (((F _).mul (F _)).mul (F _).matrix_conjTranspose).mul (F _).matrix_conjTranspose

theorem gaugeDensity_continuous {n:Shape} (β:ℝ) :
    Continuous (gaugeDensity (n:=n) β) := by
  unfold gaugeDensity
  apply continuous_finset_prod
  intro x _
  apply continuous_finset_prod
  intro μ _
  apply continuous_finset_prod
  intro ν _
  by_cases h:μ<ν
  · simp only [if_pos h,plaquetteWeight]
    exact (Real.continuous_exp.comp (continuous_const.mul
      (traceReal_continuous.comp (plaquette_continuous x μ ν)))).mul
      (collar_continuous.comp (plaquette_continuous x μ ν))
  · simp only [if_neg h]
    exact continuous_const

end
end Thermal.ActualU1GaugeContinuityU01
end

/-! Rectangular adaptation of n1/research/mass_gap_u01_admitted_spectral_20261228/ActualU1AdjointChordU01.lean at 7b56eecdf. -/
section
namespace Thermal.ActualU1AdjointChordU01
noncomputable section
open scoped Matrix Matrix.L2OpNorm
open ActualFiniteSU2OverlapU01 ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01
open ActualU1MatrixSpectralU01

theorem actual_adjoint_plaquette_admitted {n:Shape} (β:ℝ) (U:Config n)
    (h:gaugeDensity β U≠0) (x:Site n) (μ ν:Fin 4) (hμν:μ<ν) :
    ‖adMatrix (plaquetteGroup U x μ ν)-1‖<(1/40:ℝ) := by
  have hb := adjoint_chord_le (plaquetteGroup U x μ ν)
  rw [plaquette_group_matrix] at hb
  have ha := actual_plaquette_admitted β U h x μ ν hμν
  linarith

end
end Thermal.ActualU1AdjointChordU01
end
