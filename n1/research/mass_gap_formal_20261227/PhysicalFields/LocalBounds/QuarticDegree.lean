import LocalBounds.ChartAxis
import LocalBounds.PhysicalTensor
import LocalBounds.WeightSpace
import LocalBounds.DottedPowers
/-! A dotted quartic and a scalar need only their original covariance. -/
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

variable {B : BoostCover.Tensor 4 0 →ₗ[ℂ] V}

theorem Compose.degree_zero (x : V)
    (cov : formCovariant s T read (fun _ : Unit => x) (fun _ i => i)) (n : Spatial) :
    x ∈ weightSpace s T n read 0 := by
  apply weight_component cov ()
  intro e he
  simp [packetWeight]

theorem Compose.four_scale (z : Z) (d : ℂ) :
    fourDotted (d • z) = d^4 • fourDotted z := by
  funext i k
  simp only [fourDotted,Pi.smul_apply,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,mul_pow]
  rw [mul_mul_mul_comm,←pow_add,Nat.sub_add_cancel (by omega : i.val ≤ 4)]

theorem Compose.quartic_degree
    (cov : formCovariant s T read (fun z => B (fourDotted z)) pullSpinor)
    (hz : direction z 0 = 1) :
    B (fourDotted z) ∈ weightSpace s T (rayAxis z) read 2 := by
  apply weight_component cov z
  intro e he
  have h := congrArg (fun x => B (fourDotted x)) (boost_eigenline hz he.1)
  dsimp only at h
  rw [four_scale,map_smul,packet_power,show ((4:ℕ):ℝ)/2 = 2 by norm_num] at h
  exact h

theorem Compose.chart_factor (c : ℂ) :
    ∃ d : ℂ, d ≠ 0 ∧ chartSpin c = d • ((1,c) : Z) := by
  exact ⟨_,Complex.ofReal_ne_zero.mpr (inv_ne_zero
    (Real.sqrt_pos.mpr (BoostCover.den_pos c)).ne'),rfl⟩

theorem Compose.quartic_sample_degree
    (cov : formCovariant s T read (fun z => B (fourDotted z)) pullSpinor) (c : ℂ) :
    B (fourDotted (1,c)) ∈ weightSpace s T (rayAxis (chartSpin c)) read 2 := by
  have h := quartic_degree cov (chart_normalized c)
  obtain ⟨d,hd,hc⟩ := chart_factor c
  have eq : fourDotted (chartSpin c) = d^4 • fourDotted (1,c) := by rw [hc,four_scale]
  rw [eq,map_smul] at h
  exact (Submodule.smul_mem_iff _ (pow_ne_zero 4 hd)).mp h

#print axioms XuGap.Compose.degree_zero
#print axioms XuGap.Compose.four_scale
#print axioms XuGap.Compose.quartic_degree
#print axioms XuGap.Compose.chart_factor
#print axioms XuGap.Compose.quartic_sample_degree
end XuGap
