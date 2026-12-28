import BandFrame
import LocalBounds.PositiveChart
import LocalBounds.PointWeight
import LocalBounds.OperatorTest

/-!
# The operator transfer estimate in physical energy units

Both external legs use the true band projections. The estimate is
uniform in the axis, the physical length and the transfer radius.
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

include g pos unit mul strong cov in
theorem band_spin (hn : ‖n‖ = 1) (hu : u ∈ Ioc (0:ℝ) 1) (w : H) :
    s.P 1 (T (Compose.spinBoost n u) (s.P u w)) = T (Compose.spinBoost n u) (s.P u w) := by
  obtain ⟨X,ms,η,S,act⟩ := translation_model g pos
  exact boost_low_physical g (spinBoosts act T unit mul strong cov) act hn hu le_rfl w

theorem real_packet (hu : 0 < u) (j : ℝ) : packetWeight j u = (↑(u^j) : ℂ) := by
  rw [packetWeight,Real.exp_neg,← one_div u,boost_weight hu]

include g pos unit mul strong cov in
theorem boosted (hr : 0 < r) (τ : Translations H)
    (law : ∀ B x, τ.orbit B (r • x) = (m.tr u).orbit B x)
    (A : Point s) (l : ℕ)
    (hn : ‖n‖ = 1)
    (weight : pointWeight (fun z t => T (Compose.spinBoost z t)) n ((l:ℝ)+1/2) A)
    (f : CompactTransfer) (hu : u ∈ Ioc (0:ℝ) 1) (hρ : 0 < ρ)
    (hk : 0 < K) (small : ∀ k, f.f k ≠ 0 → ‖k‖ ≤ K*(u/r*ρ))
    (cost : (∫ x, ‖inverseKernel f.test x‖) ≤ L)
    (hf : 0 ≤ F)
    (smear : ∀ R : Spatial ≃ₗᵢ[ℝ] Spatial, ∀ b : Fin 3 → ℝ, (∀ i, 0 < b i) →
      ‖∫ y, boxKernel spatialKernel b 0 y •
        (m.tr 1).orbit (A.block 1) (merge (0,R y))‖ ≤ F * √(b 0 * b 1 * b 2)) :
    ‖offsetRead (fun z => τ.orbit (A.block u) (coordinates z)) 0 f‖ ≤ (L * F * K^((3:ℝ)/2)) *
      (u^(l+1) * √u) * (ρ * √ρ) := by
  obtain ⟨R,hR⟩ := choose_axes hn
  let x := fun y : Spatial => merge (0,R y)
  have hx : Continuous x := merge.continuous.comp (continuous_const.prodMk R.continuous)
  let V := T (Compose.spinBoost n u)
  have hV := band_spin g pos T unit mul strong cov hn hu
  obtain ⟨hb,hw⟩ := contractions s hu.1 V
  let W := V.toContinuousLinearEquiv.toContinuousLinearMap * s.P u
  let Z := fun z => τ.orbit (A.block u) (coordinates z)
  let Y := fun y => (m.tr 1).orbit (A.block 1) (x y)
  have step (y) : Z (pull R n u r y) =
      (↑(u^((l:ℝ)+1/2)) : ℂ) • (ContinuousLinearMap.adjoint W * Y y * W) := by
    dsimp only [Z]
    rw [physical_pull R hn hu.1,law,← real_packet hu.1]
    exact between m A hu.1 V hV (spinTest (Compose.spinBoost n u))
      (cov _) _ (weight u hu) (x y)
  exact scaled_box (A := Z) (D := Y) l f hu hρ hr hk small cost R hR
    ((τ.differentiable _).continuous.comp coordinates.continuous)
    (fun _ => τ.bound _ _)
    (((m.tr 1).differentiable _).continuous.comp hx)
    (fun _ => (m.tr 1).bound _ _)
    (translated τ (A.block u) (fun _ => rfl) _ _ hb hw step) hf (smear R)


include g pos unit mul strong cov in
theorem tested (hr : 0 < r) (A : Point (sector s hr)) (l : ℕ)
    (hn : ‖n‖ = 1)
    (weight : pointWeight (fun z t => T (Compose.spinBoost z t)) n ((l:ℝ)+1/2) A)
    (f : CompactTransfer) (hu : u ∈ Ioc (0:ℝ) 1) (hρ : 0 < ρ)
    (hk : 0 < K) (small : ∀ k, f.f k ≠ 0 → ‖k‖ ≤ K*(u/r*ρ))
    (cost : (∫ x, ‖inverseKernel f.test x‖) ≤ L)
    (hf : 0 ≤ F)
    (smear : ∀ R : Spatial ≃ₗᵢ[ℝ] Spatial, ∀ b : Fin 3 → ℝ, (∀ i, 0 < b i) →
      ‖∫ y, boxKernel spatialKernel b 0 y •
        ((motion m hr).tr 1).orbit (A.block 1) (merge (0,R y))‖ ≤ F * √(b 0 * b 1 * b 2)) :
    ‖operatorTest m (u/r) f (A.block u)‖ ≤ (L * F * K^((3:ℝ)/2)) *
      (u^(l+1) * √u) * (ρ * √ρ) :=
  boosted (generators g hr) (positive hr pos) T unit mul strong (scaled_motion m hr T cov)
    hr (m.tr (u/r)) (fun _ _ => rfl) A l hn weight f hu hρ hk small cost hf smear

include g pos unit mul strong cov in
theorem single_test (A : Point s) (l : ℕ)
    (hn : ‖n‖ = 1)
    (weight : pointWeight (fun z t => T (Compose.spinBoost z t)) n ((l:ℝ)+1/2) A)
    (f : CompactTransfer) (hu : u ∈ Ioc (0:ℝ) 1) (hρ : 0 < ρ)
    (hk : 0 < K) (small : ∀ k, f.f k ≠ 0 → ‖k‖ ≤ K*(u*ρ))
    (cost : (∫ x, ‖inverseKernel f.test x‖) ≤ L)
    (hf : 0 ≤ F)
    (smear : ∀ R : Spatial ≃ₗᵢ[ℝ] Spatial, ∀ b : Fin 3 → ℝ, (∀ i, 0 < b i) →
      ‖∫ y, boxKernel spatialKernel b 0 y •
        (m.tr 1).orbit (A.block 1) (merge (0,R y))‖ ≤ F * √(b 0 * b 1 * b 2)) :
    ‖operatorTest m (u) f (A.block u)‖ ≤ (L * F * K^((3:ℝ)/2)) *
      (u^(l+1) * √u) * (ρ * √ρ) := by
  exact boosted g pos T unit mul strong cov zero_lt_one (m.tr u) (by simp)
    A l hn weight f hu hρ hk (by simpa only [div_one] using small) cost hf smear

#print axioms XuGap.EnergyUnits.band_spin
#print axioms XuGap.EnergyUnits.real_packet
#print axioms XuGap.EnergyUnits.boosted
#print axioms XuGap.EnergyUnits.tested
#print axioms XuGap.EnergyUnits.single_test
end EnergyUnits
end XuGap
