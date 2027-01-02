import MinorCombined
import MinorContinuous
import MinorQuotient

/-! # Simultaneous normalized heat replacement for the physical column -/
namespace Paper.Occupied
open MeasureTheory ConnectedCutoff
noncomputable section
variable {N : ℕ+} {k : ℕ} {m : ℝ} (cut : Lattice N)
variable (μ : Measure (GaugeField (N*2)))

def baseMoment (O : GaugeField (N*2) → Grassmann N) :=
  ∫ U, amplitude cut (fermionLinks U) (O U) ∂μ

def heatMoment (O : GaugeField (N*2) → Grassmann N) :=
  ∫ U, heatReading cut U (O U) ∂μ

def heatError (N : ℕ+) (p : ℕ) : ℝ :=
  Real.exp (196686 / (N.val:ℝ)^(p+1)) - 1

variable {μ} (h : ∀ᵐ U ∂μ, Regular (fermionLinks U))
include h

theorem base_vacuum :
    baseMoment cut μ (fun _ => 1) = (massPartition cut μ 0 : ℂ) := by
  rw [baseMoment,mass_partition_value cut h le_rfl zero_le_one]
  refine integral_congr_ae ?_
  filter_upwards [h] with U hu
  rw [amplitude,map_one,YM.CF.act_one]
  exact physical_vacuum cut _ hu

variable [IsFiniteMeasure μ] (p b : ℕ) (hm : 0 < m) (hm1 : m ≤ 1)
variable (hb : m⁻¹ ≤ (N.val:ℝ)^b)
variable (hp : ((p+b+9:ℕ):ℝ) ≤ Real.log (N.val:ℝ))
include hm hm1 hb hp

theorem heat_moment_error (x : Fin k → Lattice N) (l : Fin k → Field)
    (Z : Matrix Field Field ℂ) :
    ‖heatMoment cut μ (column x l Z) - baseMoment cut μ (column x l Z)‖ ≤
      (∏ i, ∑ a, ‖Z (l i) a‖ * minorFieldFactor (Real.sqrt m)⁻¹ a) *
        (heatError N p * massPartition cut μ m) := by
  have ha := amplitude_integrable cut h (column_tame x l Z)
  have ht : Integrable (fun U => heatReading cut U (column x l Z U)) μ :=
    heat_integrable cut h (column_tame x l Z)
  rw [heatMoment,baseMoment,← integral_sub ht ha,massPartition,
    ← integral_const_mul,← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans ?_
  apply integral_mono_ae (ht.sub ha).norm
    (((gluino_mass_integrable cut h m).norm.const_mul _).const_mul _)
  filter_upwards [h] with U hu
  exact heat_column_bound cut U hu p b hm hm1 hb hp x l Z

theorem heat_vacuum_error :
    ‖heatMoment cut μ (fun _ => 1) - baseMoment cut μ (fun _ => 1)‖ ≤
      heatError N p * massPartition cut μ m := by
  have e := heat_moment_error cut h p b hm hm1 hb hp
    (Fin.elim0 : Fin 0 → Lattice N) (Fin.elim0 : Fin 0 → Field) 0
  have hz : column (Fin.elim0 : Fin 0 → Lattice N) (Fin.elim0 : Fin 0 → Field) 0 =
      (fun _ => 1) := by funext U; simp [column]
  simpa [hz] using e

theorem heat_quotient (x : Fin k → Lattice N) (l : Fin k → Field)
    (Z : Matrix Field Field ℂ) (h0 : 0 < massPartition cut μ 0)
    (hs : 2 * heatError N p * massPartition cut μ m ≤ massPartition cut μ 0) :
    heatMoment cut μ (fun _ => 1) ≠ 0 ∧
    ‖heatMoment cut μ (column x l Z) / heatMoment cut μ (fun _ => 1) -
      baseMoment cut μ (column x l Z) / baseMoment cut μ (fun _ => 1)‖ ≤
      2 * (∏ i, ∑ a, ‖Z (l i) a‖ * minorFieldFactor (Real.sqrt m)⁻¹ a) *
        heatError N p * (massPartition cut μ m / massPartition cut μ 0) *
          (1 + massPartition cut μ m / massPartition cut μ 0) := by
  have hd : ‖baseMoment cut μ (fun _ => 1)‖ = massPartition cut μ 0 := by
    rw [base_vacuum cut h,Complex.norm_real,Real.norm_of_nonneg h0.le]
  have hd' : 0 < ‖baseMoment cut μ (fun _ => 1)‖ := hd.symm ▸ h0
  have hs' := hs.trans_eq hd.symm
  have q := minor_quotient_bound (weighted_factor_nonneg l Z m)
    (show 0 ≤ massPartition cut μ m from integral_nonneg fun _ => norm_nonneg _)
    (show 0 ≤ heatError N p from sub_nonneg.mpr (Real.one_le_exp (by positivity))) hd'
    ((norm_integral_le_integral_norm _).trans (mass_moment cut h hm hm1 x l Z))
    (heat_moment_error cut h p b hm hm1 hb hp x l Z)
    (heat_vacuum_error cut h p b hm hm1 hb hp) hs'
  rw [hd] at q
  exact q

end
end Paper.Occupied
