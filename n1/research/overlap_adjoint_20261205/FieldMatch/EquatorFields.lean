import EquatorModes
import MeridianProbes

/-! # Spatial error from meridian transport of the measured ordered product -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits

set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5200

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H} {Ω : H}
    {R : ℝ → ℝ → H →L[ℂ] H} {Q : ℝ → Set (H →L[ℂ] H)}
    {C A p c δ B N : ℝ} {m b n : ℕ}


open Compose UniformGradient
open Continuum (PointFamily Motion Generators Sector Charges)
variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {L ι : Type} [Group L] [TopologicalSpace L] {J : JointSpectrum H}
    {Z₀ : ContinuumSector J L ι} {F : PointMultiplet Z₀.fields.susy V τ}
    {φ : V} {C₀ : MultipletChart Z₀ F}
    {Y : Type} [AddCommGroup Y] [Module ℂ Y] {l : Y →ₗ[ℂ] V}
    {A₀ : Type} [NormedAddCommGroup A₀] [InnerProductSpace ℂ A₀] [FiniteDimensional ℂ A₀]
    {D : SphereModes A₀} {z : Z} {w : Momentum} {d e : ℝ}
    (W : ∀ i, DescendantWord C₀ φ l (components z) i)


def equator_eval (J : JointSpectrum H) (x : H) (d : ℝ) :
    Module.Dual ℂ (Op H) where
  toFun U := ⟪x,(J.cut d * U * J.cut d) x⟫_ℂ
  map_add' U V := by rw [mul_add,add_mul,ContinuousLinearMap.add_apply,inner_add_right]
  map_smul' r U := by
    rw [mul_smul_comm,smul_mul_assoc,ContinuousLinearMap.smul_apply,inner_smul_right]
    rfl

def cap_product (C₀ : MultipletChart Z₀ F) (φ : V) (z : Z) (d t : ℝ) (u : Momentum) :=
  separated_mixed C₀ (F.rayCurrent (components (bar z))) φ (ordered_coordinates t u) d

def equator_transport (C₀ : MultipletChart Z₀ F) (φ : V) (z : Z)
    (w : Momentum) (d : ℝ) (f : ℝ → Op H) : Prop :=
  ∀ x : J.resolution.smooth, ∃ e : ℝ, d ≤ e ∧
    meridian_probes (cap_product C₀ φ z e) f w
      ((innerSL ℂ (x:H)).comp (ContinuousLinearMap.apply ℂ H (x:H))) (equator_eval J x d)

theorem equator_nested (C₀ : MultipletChart Z₀ F) (v : V) (h : d ≤ e) (x : H) :
    equator_eval J x d (C₀.full v e) = ⟪x,C₀.full v d x⟫_ℂ := by
  have p : J.cut d * C₀.full v e * J.cut d = C₀.full v d := by
    rw [C₀.split,C₀.split v d,mul_add,add_mul]
    exact congrArg₂ (· + ·) (physicalPoint_nested (Z₀.fields.form (C₀.label false v)) h 0)
      (physicalPoint_nested (Z₀.fields.form (C₀.label true v)) h 0)
  change ⟪x,(J.cut d * C₀.full v e * J.cut d) x⟫_ℂ = _
  rw [p]

theorem equator_spatial_error (s : Sector J.resolution.smooth)
    (m : finite_modes D W) (hd : 0 ≤ d) (hw : ‖w‖ = 1)
    {f : ℝ → Op H} (a : finite_terms f)
    (h : equator_transport C₀ φ z w d f) : spatial_error W w d f := by
  apply norm_spatial_error
  apply diagonal_limit s (a.sub (finite_polar W d w))
  intro x
  obtain ⟨e,he,hx⟩ := h x
  obtain ⟨v,hv⟩ := capSeries_exists W m e
  have p : small_upper (fun t u => cap_product C₀ φ z e t u - capSeries W D e (v t) u) := by
    apply small_upper_congr (upper_polar_small W (hd.trans he))
    filter_upwards [hv] with t ht
    intro u hu
    rw [ht u hu.1]
    rfl
  have b := meridian_probe_limit hx (capSeries W D e) (capSeries_regular W D e) v p a
  apply b.congr'
  filter_upwards [hv] with t ht
  rw [ht _ hw,equator_nested C₀ _ he,ContinuousLinearMap.sub_apply,inner_sub_right]
  rfl

#print axioms XuGap.EnergyUnits.equator_nested
#print axioms XuGap.EnergyUnits.equator_spatial_error

end EnergyUnits
end XuGap
