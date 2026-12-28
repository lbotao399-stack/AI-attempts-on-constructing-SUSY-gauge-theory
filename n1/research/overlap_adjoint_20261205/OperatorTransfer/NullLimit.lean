import NullPlateau
import ShellSum

/-!
# The limit of shrinking anisotropic cuts

For each fixed conventional scale its plateau contains all later
supports. The constant-transfer exclusion applies without a rate.
-/
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits
open Continuum

set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5200

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s}
    {r c e : ℝ}
local notation "OpH" => H →L[ℂ] H


open Compose SpatialInsertion
attribute [local instance] spinTopology

variable (g : Generators m) (pos : ∀ v : D, 0 ≤ (⟪v,s.energy v⟫_ℂ).re)
    (T : SL2 → H ≃ₗᵢ[ℂ] H) (unit : ∀ v, T 1 v = v)
    (mul : ∀ h k v, T (h*k) v = T h (T k v))
    (strong : ∀ v, Continuous (fun h => T h v))
    (cov : ∀ h x v, m.U x (T h v) = T h (m.U (spinTest h x) v))
    {F K u ρ L : ℝ} {n : Spatial}

variable {Λ S : Type*} [AddCommGroup S] [Module ℝ S] {t : Tests S}
    {P : PointFamily m Λ} {a : Λ}

open UniformGradient Asymptotics
local notation "lo" => 𝓝[>] (0:ℝ)


variable {z : Z}

include g pos unit mul strong cov in
theorem narrow_first (hd : det z (perp z) = 1) (he : e ∈ Ioc (0:ℝ) 1) (B : OpH) :
    narrow m hd he.1 B 0 = B := by
  let f := low (1/(4*e)) (by have := he.1; positivity)
  let a := pullTest (zoom hd he.1 (radius_small 0).1) nullWindow
  have a₀ : operatorTest m e f B = B := block_read g pos T unit mul strong cov he.1 B
  have h : ∀ k, f.f k = a.f k * f.f k := by
    intro k
    by_cases hk : f.f k = 0
    · rw [hk,mul_zero]
    have b := full_support he.1 k hk
    have h₁ : a.f k = 1 := by
      apply window_one
      have h₀ : radius 0 = 1 := pow_zero _
      change ‖zoom hd he.1 (radius_small 0).1 k‖ ≤ 16
      have eq : zoom hd he.1 (radius_small 0).1 = zoom hd he.1 zero_lt_one := by congr 1
      rw [eq]
      apply le_of_mul_le_mul_left _ he.1
      linarith [zoom_first hd he k]
    rw [h₁,one_mul]
  have hh := test_product m e a f f h B
  rw [a₀] at hh
  exact hh

theorem narrow_fixed (m : Motion s) (hd : det z (perp z) = 1) (he : e ∈ Ioc (0:ℝ) 1)
    (B : OpH) (hr : 0 < r) :
    ∀ᶠ j in atTop, operatorTest m e (low r hr.ne') (narrow m hd he.1 B j) =
      narrow m hd he.1 B j := by
  have ht : Tendsto (fun j => r * ((radius j)^4 * 32)) atTop (𝓝 0) := by
    have h : Tendsto radius atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa using (((h.pow 4).mul_const 32).const_mul r)
  filter_upwards [ht.eventually_le_const zero_lt_one] with j hj
  unfold narrow
  apply test_product
  intro k
  let A := zoom hd he.1 (radius_small j).1
  change nullWindow.f (A k) = _ * nullWindow.f (A k)
  by_cases hk : nullWindow.f (A k) = 0
  · rw [hk,mul_zero]
  rw [low_symbol,multiplier_plateau,one_mul]
  rw [norm_smul,Real.norm_of_nonneg hr.le]
  refine le_trans ?_ hj
  gcongr
  exact (zoom_shrinks hd he (radius_small j) k).trans
    (mul_le_mul_of_nonneg_left (window_support (A k) hk) (by positivity))

include g in
theorem narrow_zero (loc : P.Local g pos t) (cyclic : (P.build g pos t loc).HilbertCyclic)
    (hd : det z (perp z) = 1) (he : e ∈ Ioc (0:ℝ) 1)
    {B U : OpH} (hb : B ∈ closedCuts (P.build g pos t loc) e)
    (h : Tendsto (narrow m hd he.1 B) atTop (𝓝 U)) : U = 0 := by
  have hu := (cut_closed (P.build g pos t loc) e).mem_of_tendsto h
    (Eventually.of_forall fun j => test_closed g he.1 hb _)
  have hr : ∀ j, 0 < shellRadius 1 j := by intro j; unfold shellRadius; positivity
  refine no_constant g cyclic he.1 hu hr (radii_grow zero_lt_one) ?_
  refine tendsto_const_nhds.congr fun j => ?_
  rw [← low_read _ (hr j).ne']
  exact tendsto_nhds_unique h ((((operatorTest m e (low _ (hr j).ne')).continuous.tendsto U).comp h).congr'
    (narrow_fixed m hd he B (hr j)))

#print axioms XuGap.EnergyUnits.narrow_first
#print axioms XuGap.EnergyUnits.narrow_fixed
#print axioms XuGap.EnergyUnits.narrow_zero
end EnergyUnits
end XuGap
