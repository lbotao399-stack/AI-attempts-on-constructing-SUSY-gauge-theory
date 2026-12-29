import ResidualLaw.SeaIntegrated
import ResidualLaw.SeaDiagonal
import XuGap.ActualU1ResidualStageDec30

/-! Specialize to the published stage with bare mass equal to the
spacing times the residual physical mass. No sign or nonzero
denominator premise remains, including on the zero reference. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix BigOperators ComplexConjugate
namespace XuGap
open ActualFiniteSU2OverlapU01 OriginalMeasure OriginalMeasure.Occupied
set_option maxHeartbeats 3500000
set_option maxRecDepth 5700
variable (s : ActualU1ResidualStage)
local notation "R" => s.reference
local notation "μ" => linkMeasure s.reference.geometry.n

theorem sea_stage :
    0 < (actualU1VacuumDenominator R).re ∧
    (actualU1VacuumDenominator R).re ≤ s.Z.re ∧ s.Z.im = 0 ∧
    s.Z ≠ 0 ∧ s.read 0 (fun _ i => Fin.elim0 i) = 1 := by
  have a := sea_lower R (residual_mass_nonneg s) s.mass_le_one
  have nz := sea_nonzero R (residual_mass_nonneg s) s.mass_le_one
  exact ⟨a.1,a.2,sea_real R s.mass,nz,residual_empty_read s nz⟩

theorem sea_stage_density {k : ℕ} (f : s.reference.gaugeConfig → Fin k → s.reference.slots → ℂ) :
    s.read k f = (∫ U, sea_density R s.mass U (f U) ∂μ) := by
  rw [ActualU1ResidualStage.read,ActualU1ResidualStage.num,numerator,← integral_div]
  rfl

theorem sea_stage_equation (U : s.reference.gaugeConfig) (g : s.reference.slots → ℂ) :
    eqDual R g ᵥ* majoranaMatrix U s.mass = s.eqRow U g := by
  rw [eqDual,Matrix.vecMul_smul,Matrix.vecMul_vecMul,majoranaMatrix,
    ← mul_assoc,charge_inverse,one_mul]
  rfl

theorem sea_stage_deletes (U : s.reference.gaugeConfig) (h : gaugeDensity s.reference.beta U ≠ 0) (g : s.reference.slots → ℂ) :
    Deletes (sea_source U s.mass true) (s.eqRow U g) (eqDual R g) := by
  have e : Deletes (fieldKet U s.mass) (s.eqRow U g) (-(eqDual R g)) := by
    intro a
    rw [← sea_stage_equation,field_contract h,map_neg (remove (I := s.reference.slots)),
      LinearMap.neg_apply,map_neg,neg_neg]
  have f := e.tilted
  rwa [neg_neg] at f

theorem sea_stage_contact (U : s.reference.gaugeConfig) (h : gaugeDensity s.reference.beta U ≠ 0)
    {k : ℕ} (f : Fin k → s.reference.slots → ℂ) (u g : s.reference.slots → ℂ) :
    fieldWord U s.mass (k+2) (extendTest f u (s.eqRow U g)) =
      (eqDual R g ⬝ᵥ u) * fieldWord U s.mass k f -
      ∑ j, (eqDual R g ⬝ᵥ f j) * fieldWord U s.mass k (Function.update f j u) := by
  rw [← sea_stage_equation]
  exact field_contact _ _ _ h _ _ _

theorem sea_stage_volume (f g : s.reference.slots → ℂ) :
    s.read 2 (fun U => extendTest (fun i : Fin 0 => Fin.elim0 i)
      (s.reference.physicalFieldRow f) (s.eqRow U g)) =
      (s.reference.spacing:ℂ)^4 * ((g ᵥ* (-charge)) ⬝ᵥ f) := by
  have nz := (sea_stage s).2.2.2.1
  rw [ActualU1ResidualStage.read,div_eq_iff nz,ActualU1ResidualStage.num,numerator,
    ActualU1ResidualStage.Z,denominator,← integral_const_mul]
  apply integral_congr_ae
  refine ae_of_all _ fun U => ?_
  by_cases h : gaugeDensity s.reference.beta U = 0
  · simp [h]
  dsimp only
  rw [sea_stage_contact (k:=0) s U h (fun i => Fin.elim0 i) (s.reference.physicalFieldRow f) g,
    contact_volume,fieldWord_empty,Finset.univ_eq_empty,
    Finset.sum_empty,sub_zero,mul_left_comm]

theorem sea_stage_law (hp : 0 < s.rho) :
    (∫ U, sea_weight R s.mass U ∂μ) = 1 ∧
      ∀ U, 0 ≤ sea_weight R s.mass U :=
  ⟨sea_probability R (residual_mass_pos s hp) s.mass_le_one,
    sea_weight_nonnegative R (residual_mass_pos s hp) s.mass_le_one⟩

#print axioms XuGap.sea_stage
#print axioms XuGap.sea_stage_density
#print axioms XuGap.sea_stage_equation
#print axioms XuGap.sea_stage_deletes
#print axioms XuGap.sea_stage_contact
#print axioms XuGap.sea_stage_volume
#print axioms XuGap.sea_stage_law
end XuGap
