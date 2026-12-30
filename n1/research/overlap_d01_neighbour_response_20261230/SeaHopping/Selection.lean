import SeaHopping.RealSum

/-! The lower bound survives the original link integral. Choose a direction and a coordinate at this stage after integration. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaHopping

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaWidths SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
variable {s : ActualU1ResidualStage} (hs : 0 < s.rho)

abbrev Menu (n : ℕ) := Fin 4 × Slot n

theorem walk_control (μ : Fin 4) (j : Slot s.reference.geometry.n) :
    Controlled s (walkRow μ j) 1 :=
  ⟨(walk_cont _ _).measurable,fun U _ => (walk_unit μ j U).le⟩

include hs in
theorem mean_response :
    (∑ _ : Menu s.reference.geometry.n, rate s.reference.geometry.n / 8) ≤
      ∑ t : Menu s.reference.geometry.n, response s (walkRow t.1 t.2) (readRow s t.2) := by
  refine floor_readings hs (fun t : Menu s.reference.geometry.n => walkRow t.1 t.2)
    (fun t => readRow s t.2) (fun _ => walk_cont _ _) (fun _ => continuous_const) ?_
  intro U hu
  have e := signal_floor hu s.reference.geometry.lower
  rw [signal_forward hu] at e
  simp_rw [one_trace,Complex.re_sum] at e
  unfold Menu
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,
    Fintype.sum_prod_type]
  simp only [readRow]
  push_cast
  linarith only [e]

include hs in
theorem direction_exists :
    ∃ (μ : Fin 4) (j : Slot s.reference.geometry.n),
      rate s.reference.geometry.n / 8 ≤ response s (walkRow μ j) (readRow s j) := by
  by_contra! h
  have e := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty (α:=Menu s.reference.geometry.n))
    (fun t _ => h t.1 t.2)
  exact not_lt_of_ge (mean_response hs) e

#print axioms XuGap.SeaHopping.Menu
#print axioms XuGap.SeaHopping.walk_control
#print axioms XuGap.SeaHopping.mean_response
#print axioms XuGap.SeaHopping.direction_exists

end XuGap.SeaHopping
