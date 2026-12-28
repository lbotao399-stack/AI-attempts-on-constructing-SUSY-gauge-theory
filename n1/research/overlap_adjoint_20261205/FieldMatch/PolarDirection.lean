import ArcMotion
import PhysicalFrame

/-!
# Ordered polar components at strictly positive time

Read the first descendant at both endpoints with its original two
polar rows. The angular direction is reflected before the Wilson
coefficients are read. No equatorial product enters this calculation.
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

theorem polar_mixed (C : MultipletChart Z₀ F) (φ : V) (z : Z)
    {x : FourMomentum} (hx : x.1 ≠ 0) (d : ℝ) :
    separated_mixed C (F.rayCurrent (components (bar z))) φ x d =
      ∑ i, components (bar z) i •
        separated_mixed C (F.polarA (components z) i (components z)) φ x d := by
  rw [null_rows,Fin.sum_univ_two]
  simp only [spinEval,sep_mixed C _ _ hx]
  have e (a b : ℂ) (v v' : V) :
      a • v + b • v' = a • v - (-b) • v' := by rw [neg_smul,sub_neg_eq_add]
  rw [e,sep_left C _ _ _ _ _ hx,sep_right C _ _ _ _ _ hx]
  simp only [neg_smul,sub_neg_eq_add,smul_add]
  abel

variable (W : ∀ i, DescendantWord C φ l (components z) i)

def polar_series (W : ∀ i, DescendantWord C φ l (components z) i)
    (t : ℝ) (w : Momentum) : Y :=
  ∑ i, components (bar z) i • ∑ k, (W i).c k t (spatial_reflection w) • (W i).v k

def polar_average (W : ∀ i, DescendantWord C φ l (components z) i) (t : ℝ) : Y :=
  ∑ i, components (bar z) i • ∑ k, (W i).mean k t • (W i).v k

def ordered_error (W : ∀ i, DescendantWord C φ l (components z) i) :=
  ∀ i d, 0 ≤ d → ∀ w : Momentum, ‖w‖ = 1 → 0 < w 0 →
    Tendsto (fun t =>
      angular_mixed C (F.polarA (components z) i (components z)) φ d t (spatial_reflection w) -
        ∑ k, (W i).c k t (spatial_reflection w) • C.full (l ((W i).v k)) d) atTop (𝓝 0)

theorem polar_limit (h : ordered_error W) {d : ℝ} (hd : 0 ≤ d)
    {w : Momentum} (hw : ‖w‖ = 1) (hp : 0 < w 0) :
    Tendsto (fun t => separated_mixed C (F.rayCurrent (components (bar z))) φ
      (ordered_coordinates t w) d - C.full (l (polar_series W t w)) d) atTop (𝓝 0) := by
  have k := tendsto_finset_sum Finset.univ fun i _ =>
    (h i d hd w hw hp).const_smul (components (bar z) i)
  simp only [smul_zero,Finset.sum_const_zero] at k
  apply k.congr'
  filter_upwards with t
  have ht : 0 < (ordered_coordinates t w).1 := by
    rw [ordered_components]
    exact mul_pos (Real.exp_pos _) hp
  rw [polar_mixed C φ z ht.ne']
  simp only [polar_series,angular_mixed,upper_position t hp,smul_sub,Finset.sum_sub_distrib,
    map_sum,map_smul,Finset.sum_apply,Pi.smul_apply]

#print axioms XuGap.EnergyUnits.polar_mixed
#print axioms XuGap.EnergyUnits.polar_limit
end EnergyUnits
end XuGap
