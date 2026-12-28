import LocalBounds.PhysicalTensor
import LocalBounds.ChiralAction
import LocalBounds.WeightSpace
import LocalBounds.AxisWhole
/-! The original vector current on null and transverse real directions. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap ContDiff ENat
namespace XuGap
open Compose UniformGradient
open Continuum
open Displace.Terms
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {e : ℝ}
    {g : Generators m} {Λ : Type*} {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {F : PointFamily m Λ} {q : Charges g F.grade} {ℓ : Fin 4 → Λ}
    {z : UniformGradient.Z} {w : Momentum} {v : ℂ}
    {M : PointMultiplet q.physical V τ} {R : SU2 →* (V ≃ₗ[ℂ] V)}
    {encode : Hook.S → τ} {read : ℝ → V →ₗ[ℂ] Op H}
local notation "OpH" => H →L[ℂ] H
local notation "lo" => 𝓝[>] (0:ℝ)
attribute [local instance] spinTopology spinSpace spinT2 spinCompact
  spinCountable spinContinuous spinBorel spinMeasMul
attribute [local instance] rotation_compact rotationSpace rotationBorel rotationMeasMul




variable {α : Type} {n : Spatial} {j : ℝ} {T : SL2 → H ≃ₗᵢ[ℂ] H}

open Spectral

theorem Compose.boost_null (hz : direction z 0 = 1) (he : 0 < e) :
    e • spinTest (spinBoost (rayAxis z) e) (direction z) = direction z := by
  let v := Spectral.split (direction z)
  have h₀ : v.1 = 1 := hz
  have h₁ : v.2 = rayAxis z := rfl
  have h₂ : ⟪rayAxis z,v.2⟫_ℝ = 1 := by
    rw [h₁,real_inner_self_eq_norm_sq,ray_axis_unit hz,one_pow]
  have h : e • Spectral.boost (rayAxis z) e v = v := by
    apply Prod.ext
    · simp only [Spectral.boost,Prod.smul_fst,smul_eq_mul,h₀,h₂]
      rw [sub_self,mul_zero,zero_add,add_div,add_self_div_two,one_div,mul_inv_cancel₀ he.ne']
    · change e • (v.2 + (((v.1 + ⟪rayAxis z,v.2⟫_ℝ) / e -
        e * (v.1 - ⟪rayAxis z,v.2⟫_ℝ))/2 - ⟪rayAxis z,v.2⟫_ℝ) • rayAxis z) = v.2
      rw [h₂,h₀,h₁,sub_self,mul_zero,sub_zero,add_div,add_self_div_two,one_div,
        sub_smul,one_smul,add_sub_cancel,smul_inv_smul₀ he.ne']
  have k := spin_boost_test (ray_axis_unit hz) he v
  have hv : merge v = direction z := merge_split _
  rw [hv] at k
  rw [k,← map_smul,h,hv]

def Compose.vectorCurrent (M : PointMultiplet q.physical V τ) (w : Spacetime) :=
  D1.jz M (firstRow w) 0 + D1.jz M (secondRow w) 1

theorem Compose.current_scale (M : PointMultiplet q.physical V τ) (w : Spacetime) (r : ℝ) :
    vectorCurrent M (r • w) = (r:ℂ) • vectorCurrent M w := by
  simp [vectorCurrent,D1.jz,D1.mix,firstRow,secondRow]
  match_scalars <;> simp <;> ring

theorem Compose.current_null (M : PointMultiplet q.physical V τ) (z : Z) :
    vectorCurrent M (direction z) = D1.mix (bar z) (D1.jz M z) := by
  simp only [vectorCurrent,D1.jz,D1.mix,firstRow,secondRow,direction,ray_real]
  simp [ray,symbol,bar,UniformGradient.axis,EuclideanSpace.single_apply]
  match_scalars <;> ring_nf
  all_goals simp [Complex.I_sq]
  all_goals ring

theorem Compose.current_even (M : PointMultiplet q.physical V τ) (w : Spacetime) :
    testParity M false (vectorCurrent M w) := by
  intro f
  simp [vectorCurrent,D1.jz,D1.mix,M.hJ]

#print axioms XuGap.Compose.boost_null
#print axioms XuGap.Compose.current_scale
#print axioms XuGap.Compose.current_null
#print axioms XuGap.Compose.current_even
end XuGap
