import PolarModes

/-!
# Testing the spatial coefficients using only positive-time products

The errors for the finitely many endpoints need only vanish separately.
Evaluation in a spatial direction is made on the local coefficients.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits
open Compose UniformGradient
open Continuum (PointFamily Motion Generators Sector Charges)

set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5500

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {L ι : Type} [Group L] [TopologicalSpace L] {J : JointSpectrum H}
    {Z₀ : ContinuumSector J L ι} {F : PointMultiplet Z₀.fields.susy V τ}
    {φ : V} {C : MultipletChart Z₀ F}
    {Y : Type} [AddCommGroup Y] [Module ℂ Y] {l : Y →ₗ[ℂ] V}
    {A : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A] [FiniteDimensional ℂ A]
    {D : SphereModes A} {z : Z} {R : SpinSlots 1 5 →ₗ[ℂ] V}

variable (W : ∀ i, DescendantWord C φ l (components z) i)

def polar_test (C : MultipletChart Z₀ F) (l : Y →ₗ[ℂ] V) (j : BandTest H) :
    Y →ₗ[ℂ] ℂ where
  toFun v := j.probe true (C.full (l v) j.d)
  map_add' := by intros; simp only [map_add,Pi.add_apply]
  map_smul' := by intros; simp only [map_smul,Pi.smul_apply,RingHom.id_apply]

theorem polar_arc_limit (h : ordered_error W) (j : BandTest H) (a : SphereArc) :
    Tendsto (fun t => arc_U_read C φ z a j t -
      polar_test C l j (polar_difference W t a)) atTop (𝓝 0) := by
  have left := left_mem_Icc.mpr (zero_le_one (α := ℝ))
  have right := right_mem_Icc.mpr (zero_le_one (α := ℝ))
  have e := (polar_limit W h j.nonneg (a.unit 1 right) (a.upper 1 right)).sub
    (polar_limit W h j.nonneg (a.unit 0 left) (a.upper 0 left))
  rw [sub_zero] at e
  have k := (j.probe true).continuous.continuousAt.tendsto.comp e
  rw [map_zero] at k
  apply k.congr'
  filter_upwards with t
  simp only [arc_U_read,SphereArc.point,polar_difference,polar_test,LinearMap.coe_mk,
    AddHom.coe_mk,Function.comp_apply,map_sub,Pi.sub_apply]
  abel

theorem polar_sample_limit (h : ordered_error W) (D : SphereModes A) (j : BandTest H) (x : A) :
    Tendsto (fun t => read_U C φ D z x j t -
      polar_test C l j (D.sample (polar_difference W t) x)) atTop (𝓝 0) := by
  have e := tendsto_finset_sum (D.weights x).support fun a _ =>
    (polar_arc_limit W h j a).const_smul (D.weights x a)
  simpa only [read_U,SphereModes.sample_apply,smul_zero,Finset.sum_const_zero,smul_sub,
    Finset.sum_sub_distrib,map_sum,map_smul] using e

theorem polar_direction_limit (h : ordered_error W) (m : finite_modes D W)
    (j : BandTest H) {w : Momentum} (hw : ‖w‖ = 1) :
    Tendsto (fun t => polar_test C l j (polar_series W t w) -
      (polar_test C l j (polar_average W t) + read_U C φ D z (D.ev w) j t)) atTop (𝓝 0) := by
  have k := (polar_sample_limit W h D j (D.ev w)).neg
  rw [neg_zero] at k
  apply k.congr'
  filter_upwards [polar_recovery W m] with t ht
  rw [ht w hw,map_add]
  abel

#print axioms XuGap.EnergyUnits.polar_arc_limit
#print axioms XuGap.EnergyUnits.polar_sample_limit
#print axioms XuGap.EnergyUnits.polar_direction_limit
end EnergyUnits
end XuGap
