import LocalBounds.HighSum
import LocalBounds.WeylLaw
import Mathlib.LinearAlgebra.Multilinear.Basic

/-!
# Dotted symmetric powers and their physical boost law

Only the diagonal field at normalized spinors needs to be an actual
odd point label. Covariance of the underlying multilinear tensor
supplies its extremal weight, including the normalization exponent.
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

open UniformGradient
local notation "OpH" => H →L[ℂ] H
variable {k h : ℕ} {X Y : ℝ → H →L[ℂ] H} {z z₀ : UniformGradient.Z}

theorem Compose.spinor_scale (hz₀ : direction z₀ 0 = 1) (z : UniformGradient.Z) :
    ∃ (c : ℂ) (y : UniformGradient.Z), direction y 0 = 1 ∧ z = c • y := by
  by_cases hz : z = 0
  · exact ⟨0,z₀,hz₀,by rw [hz,zero_smul]⟩
  have h := UniformGradient.future hz
  let c : ℂ := ((Real.sqrt (direction z 0))⁻¹ : ℝ)
  have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_pos.mpr h).ne')
  refine ⟨c⁻¹,c • z,?_,(inv_smul_smul₀ hc z).symm⟩
  unfold direction
  rw [ray_scale,show c = (((Real.sqrt (direction z 0))⁻¹ : ℝ):ℂ) from rfl,
    Complex.conj_ofReal,← Complex.ofReal_mul,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero]
  change (Real.sqrt (direction z 0))⁻¹ * (Real.sqrt (direction z 0))⁻¹ * direction z 0 = 1
  rw [← mul_inv,← sq,Real.sq_sqrt h.le,inv_mul_cancel₀ h.ne']

theorem Compose.packet_power (e : ℝ) (k : ℕ) :
    packetWeight (1/2) e ^ k = packetWeight ((k:ℝ)/2) e := by
  induction k with
  | zero => simp [packetWeight]
  | succ k ih =>
    rw [pow_succ,ih,Nat.cast_succ,add_div,packet_add]

theorem Compose.diagonal_scale {V : Type*} [AddCommGroup V] [Module ℂ V]
    (A : MultilinearMap ℂ (fun _ : Fin k => UniformGradient.Z) V)
    (c : ℂ) (z : UniformGradient.Z) :
    A (fun _ => c • z) = c ^ k • A (fun _ => z) := by
  simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
    A.map_smul_univ (fun _ => c) (fun _ => z)

abbrev Compose.dottedTensor (D : Submodule ℂ H) (k : ℕ) :=
  MultilinearMap ℂ (fun _ : Fin k => UniformGradient.Z) (D → D → ℂ)

def Compose.tensorCovariant (T : SL2 → H ≃ₗᵢ[ℂ] H) (A : dottedTensor D k) :=
  ∀ h z, ∀ u v x y : D, T h u = (x:H) → T h v = (y:H) →
    A (fun _ => z) x y = A (fun _ => pullSpinor h z) u v

theorem Compose.power_weight (A : dottedTensor D k) (cov : tensorCovariant T A)
    (hz : direction z 0 = 1) {P : Point s}
    (hp : ∀ u v, P.form u v = A (fun _ => z) u v) :
    spinWeight T (rayAxis z) ((k:ℝ)/2) P := by
  intro e he u v x y hx hy
  rw [hp,hp,cov _ z u v x y hx hy,← packet_power]
  have h := diagonal_scale A (packetWeight (1/2) e) (pullSpinor (spinBoost (rayAxis z) e) z)
  rw [boost_eigenline hz he.1] at h
  exact congrFun (congrFun h u) v

#print axioms XuGap.Compose.spinor_scale
#print axioms XuGap.Compose.packet_power
#print axioms XuGap.Compose.diagonal_scale
#print axioms XuGap.Compose.power_weight
end XuGap
