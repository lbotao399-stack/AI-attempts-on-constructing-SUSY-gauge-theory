import XuGap.RotationHomotopy

/-! The derivative in the first integration by parts uses a different readout. There is no charge or asymptotic hypothesis on that readout. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped InnerProductSpace
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped Classical ComplexConjugate
variable {V T W : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup T] [Module ℂ T] [AddCommGroup W] [Module ℂ W]
    (R : RotationFields V) (F : RotationTests T)
    (φ ψ : T →ₗ[ℂ] V →ₗ[ℂ] W)
    (hq : ∀ h v, φ h (R.q v) = 0)
    (hp : ∀ i h v, φ h (R.p i v) = -ψ (F.p i h) v)
    (hd : ∀ i h v, φ h (R.d i v) = -ψ (F.d i h) v)

include hq hp hd in
set_option maxHeartbeats 4000000 in
theorem flux_first :
    R.flux F φ = R.reducedRow F φ 0 + R.reducedRow F φ 1 := by
  have pm (h : T) (i k : Fin 2) := R.pm_block (φ h) (hq h) i k
  have mm (h : T) (i k : Fin 2) := R.mm_block (φ h) (hq h) i k
  simp only [RotationFields.flux, RotationFields.fluxRow, RotationFields.reducedRow,
    R.pp_block,pm,mm]
  simp only [RotationFields.L, RotationFields.v₀, map_add,map_sub,map_smul,hp,hd,
    F.p_z_velocity, F.p_y_velocity, F.d_z_velocity, F.d_y_velocity,F.pd,F.pp,F.dd,
    LinearMap.add_apply,LinearMap.smul_apply,eq_neg_of_add_eq_zero_left F.traceless]
  simp only [spinEpsilon,if_true,show (0 : Fin 2) ≠ 1 by decide,show (1 : Fin 2) ≠ 0 by decide,
    if_false,smul_zero,zero_smul]
  module

include hq hp hd in
set_option maxHeartbeats 1400000 in
theorem flux_cancel (χ : T →ₗ[ℂ] V →ₗ[ℂ] W)
    (cq : ∀ h v, χ h (R.q v) = 0)
    (cp : ∀ i h v, χ h (R.p i v) = -φ (F.p i h) v)
    (cd : ∀ i h v, χ h (R.d i v) = -φ (F.d i h) v) : R.flux F φ = 0 := by
  have d₀ := R.dA (χ (F.g (F.pf 1))) (cq _) 0
  have d₁ := R.dA (χ (F.g (F.pf 0))) (cq _) 1
  have p₀ := R.pA (χ (F.g (F.df 1))) (cq _) 0
  have p₁ := R.pA (χ (F.g (F.df 0))) (cq _) 1
  simp only [cd,cp,F.pg_one,F.pg_two,F.dg,F.pd,F.dd,F.pp,map_add,map_sub,
    LinearMap.add_apply, LinearMap.sub_apply] at d₀ d₁ p₀ p₁
  rw [flux_first R F φ ψ hq hp hd]
  unfold RotationFields.reducedRow
  linear_combination (norm := module) d₀ - d₁ - p₀ + p₁

#print axioms XuGap.NativeSchwartz.flux_first
#print axioms XuGap.NativeSchwartz.flux_cancel
end XuGap.NativeSchwartz
