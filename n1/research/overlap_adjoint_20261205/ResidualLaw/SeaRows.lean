import ResidualLaw.SeaDegree
import XuGap.ActualU1FiniteWellDefined

/-! Physical equation insertions use the moving Dirac operator. Row
coordinates keep their original order, including coincident labels. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped Matrix Matrix.L2OpNorm
namespace XuGap
open ActualFiniteSU2OverlapU01 ActualU1SourceWellDefinedU01 ActualU1AdmittedPolarityU01
  ActualU1GaugeContinuityU01
set_option maxHeartbeats 2900000
set_option maxRecDepth 4900

variable (r : ActualU1FiniteRegulator)
local notation "Z" => denominator (n:=r.geometry.n) r.beta

open ActualMicroscopicRowsU01

def SeaRow (f : ℝ → r.gaugeConfig → r.slots → ℂ) : Prop :=
  ∃ u v : r.gaugeConfig → r.slots → ℂ, Continuous u ∧ Continuous v ∧
    ∀ t U, gaugeDensity r.beta U ≠ 0 → f t U = u U + (t:ℂ) • v U

theorem sea_fixed_row (f : r.gaugeConfig → r.slots → ℂ) (hf : Continuous f) :
    SeaRow r (fun _ => f) :=
  ⟨f,fun _ => 0,hf,continuous_const,fun _ _ _ => by simp⟩

theorem sea_field_row (f : r.slots → ℂ) :
    SeaRow r (fun _ _ => r.physicalFieldRow f) :=
  sea_fixed_row r _ continuous_const

theorem sea_current_row (x : Site r.geometry.n) (μ α : Fin 4) :
    SeaRow r (fun _ U => supercurrentRow U x μ α) :=
  sea_fixed_row r _ (actual_supercurrentRow_continuous x μ α)

theorem sea_trace_row (x : Site r.geometry.n) (α : Fin 4) :
    SeaRow r (fun _ U => curvatureTraceRow U x α) :=
  sea_fixed_row r _ (actual_curvatureTraceRow_continuous x α)

theorem sea_equation_row (f : r.slots → ℂ) :
    SeaRow r (fun t U => equationRow r.spacing t U f) := by
  let a : ℂ := (r.spacing * Real.sqrt r.spacing : ℝ)
  let z : r.slots → ℂ := fun i => a * ∑ j : r.slots, f j * (1 : Op r.geometry.n) j i
  let u := fun U => actualEquationExtension r U f
  have hu : Continuous u := actualEquationExtension_continuous r f
  refine ⟨u,fun U => z - u U,hu,continuous_const.sub hu,?_⟩
  intro t U h
  dsimp only
  rw [show u U = r.physicalEquationRow U f from actualEquationExtension_eq r U f h]
  funext i
  simp only [FixedRegulator.physicalEquationRow,equationRow,masslessTuning,massive,Complex.ofReal_zero,Matrix.add_apply,
    Matrix.smul_apply,smul_eq_mul,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,z,a,
    Complex.ofReal_sub,Complex.ofReal_one]
  rw [mul_sub (t:ℂ)]
  simp only [Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem SeaRow.add {f g : ℝ → r.gaugeConfig → r.slots → ℂ} (hf : SeaRow r f) (hg : SeaRow r g) :
    SeaRow r (fun t U => f t U + g t U) := by
  obtain ⟨u,v,hu,hv,he⟩ := hf
  obtain ⟨a,b,ha,hb,hi⟩ := hg
  refine ⟨u+a,v+b,hu.add ha,hv.add hb,fun t U h => ?_⟩
  dsimp only
  rw [he t U h,hi t U h,Pi.add_apply,Pi.add_apply,smul_add,add_add_add_comm]

theorem SeaRow.mul {f : ℝ → r.gaugeConfig → r.slots → ℂ} (hf : SeaRow r f)
    {g : r.gaugeConfig → ℂ} (hg : Continuous g) :
    SeaRow r (fun t U => g U • f t U) := by
  obtain ⟨u,v,hu,hv,he⟩ := hf
  refine ⟨fun U => g U • u U,fun U => g U • v U,hg.smul hu,hg.smul hv,fun t U h => ?_⟩
  dsimp only
  rw [he t U h,smul_add,smul_comm (g U) (t:ℂ)]

#print axioms XuGap.SeaRow
#print axioms XuGap.sea_fixed_row
#print axioms XuGap.sea_field_row
#print axioms XuGap.sea_current_row
#print axioms XuGap.sea_trace_row
#print axioms XuGap.sea_equation_row
#print axioms XuGap.SeaRow.add
#print axioms XuGap.SeaRow.mul
end XuGap
