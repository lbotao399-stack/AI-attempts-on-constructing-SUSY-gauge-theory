import LocalBounds.WeylLaw
import LocalBounds.RegularImage
import LocalBounds.AxisOffset

/-!
# Restricting a fixed boost to the common domain

Use both finite dilations. The inverse is the reciprocal boost, so the
restricted map is a surjective isometry of the original domain.
-/
noncomputable section
open MeasureTheory Set Topology Filter
open scoped InnerProductSpace ENNReal ComplexConjugate
namespace XuGap
open Compose Spectral Asymptotics
open Continuum

set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 135000
set_option maxRecDepth 4300

attribute [local instance] spinTopology spinSpace spinT2 spinCompact
  spinCountable spinContinuous spinBorel spinMeasMul
attribute [local instance] rotation_compact rotationSpace rotationBorel rotationMeasMul

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s}

variable {Λ W : Type*} [AddCommGroup W] [Module ℝ W] {t : Continuum.Tests W}
    {F : Continuum.PointFamily m Λ} {b : ContDiffBump (0:ℝ)} {a c : Λ}
    (g : Generators m) (pos : ∀ v : D, 0 ≤ (⟪v,s.energy v⟫_ℂ).re)

local notation "lo" => 𝓝[>] (0:ℝ)

variable (T : SL2 → H ≃ₗᵢ[ℂ] H)
    (unit : ∀ v, T 1 v = v) (mul : ∀ h k v, T (h*k) v = T h (T k v))
    (strong : ∀ v, Continuous (fun h => T h v))
    (motion : ∀ h x v, m.U x (T h v) = T h (m.U (spinTest h x) v))
    {n : Spatial} {j : ℝ} {L : Finset UniformGradient.Chart} {v : ℂ}

variable {r e j' : ℝ} {x y : Spacetime} {U : D ≃ₗᵢ[ℂ] D}

include g pos unit mul strong motion in
theorem Compose.boost_core (hn : ‖n‖ = 1) (he : 0 < e) :
    mapsBands s (T (spinBoost n e)) (e+1/e) ∧
    ∃ U : D ≃ₗᵢ[ℂ] D, ∀ u : D, T (spinBoost n e) u = (U u:H) := by
  obtain ⟨X,ms,μ,S,action⟩ := translation_model g pos
  let B := spinBoosts action T unit mul strong motion
  refine ⟨boost_bands g B action hn he,?_⟩
  let f : D → D := fun u => ⟨T (spinBoost n e) u,boost_domain g B action hn he u⟩
  let k : D → D := fun u => ⟨T (spinBoost n e⁻¹) u,boost_domain g B action hn (inv_pos.mpr he) u⟩
  have l : Function.LeftInverse k f := by
    intro u
    apply Subtype.ext
    change T (spinBoost n e⁻¹) (T (spinBoost n e) u) = (u:H)
    rw [← mul,← spin_boost_product hn (inv_pos.mpr he) he,inv_mul_cancel₀ he.ne',
      spin_boost_one hn,unit]
  have r : Function.RightInverse k f := by
    intro u
    apply Subtype.ext
    change T (spinBoost n e) (T (spinBoost n e⁻¹) u) = (u:H)
    rw [← mul,← spin_boost_product hn he (inv_pos.mpr he),mul_inv_cancel₀ he.ne',
      spin_boost_one hn,unit]
  let U : D ≃ₗᵢ[ℂ] D := {
    toFun := f
    invFun := k
    left_inv := l
    right_inv := r
    map_add' := fun u v => Subtype.ext (map_add (T (spinBoost n e)) (u:H) (v:H))
    map_smul' := fun c v => Subtype.ext (map_smul (T (spinBoost n e)) c (v:H))
    norm_map' := fun u => (T (spinBoost n e)).norm_map u }
  exact ⟨U,fun _ => rfl⟩

omit [CompleteSpace H] in
theorem Compose.pull_product (U : D ≃ₗᵢ[ℂ] D) (A B : Ops D) (j k e : ℝ) (u v : D) :
    ⟪u,((packetWeight j e • pullOp U A) * (packetWeight k e • pullOp U B)).act v⟫_ℂ =
      packetWeight (j+k) e * ⟪U u,(A*B).act (U v)⟫_ℂ := by
  change ⟪u,packetWeight j e • U.symm (A.act (U
    (packetWeight k e • U.symm (B.act (U v)))))⟫_ℂ = _
  rw [map_smul,U.apply_symm_apply,map_smul,map_smul,inner_smul_right,inner_smul_right,
    ← U.inner_map_map u (U.symm _),U.apply_symm_apply,packet_add,mul_assoc]
  rfl

#print axioms XuGap.Compose.boost_core
#print axioms XuGap.Compose.pull_product
end XuGap
