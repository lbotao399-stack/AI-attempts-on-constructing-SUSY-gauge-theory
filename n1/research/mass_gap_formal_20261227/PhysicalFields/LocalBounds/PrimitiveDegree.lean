import LocalBounds.VectorDegree
import LocalBounds.QuarticDegree
import LocalBounds.TransverseRow
/-! Only the particular combination of the two mixed rows in the primitive
has degree two. No assertion is made for either row separately. -/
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

variable {B : BoostCover.Tensor 4 0 →ₗ[ℂ] V} {L : Finset UniformGradient.Chart}

theorem Compose.chart_current_degree
    (cov : formCovariant s T read (vectorCurrent M) (fun h w => spinTest h w)) (c : ℂ) :
    D1.mix (bar (1,c)) (D1.jz M (1,c)) ∈ weightSpace s T (rayAxis (chartSpin c)) read 1 := by
  obtain ⟨d,hd,hc⟩ := chart_factor c
  have h := vector_null_degree cov (chart_normalized c)
  have eq : vectorCurrent M (direction (chartSpin c)) =
      (conj d * d) • D1.mix (bar (1,c)) (D1.jz M (1,c)) := by
    rw [current_null,hc]
    simp [D1.mix,D1.jz,bar]
    module
  rw [eq] at h
  exact (Submodule.smul_mem_iff _ (mul_ne_zero ((map_ne_zero (starRingEnd ℂ)).mpr hd) hd)).mp h

theorem Compose.mixed_contraction (M : PointMultiplet q.physical V τ) (z : Z) :
    D1.mix (bar z) (mixedVector M z) =
      (1/2:ℂ) • leftCharge M z (diag (odd M) z) -
      (-1/(2*M.cX)) • lightDerivative M z (vectorCurrent M (direction z)) := by
  rw [current_null]
  simp only [D1.mix,mixedVector,leftCharge,bar,LinearMap.add_apply,LinearMap.smul_apply,
    map_add,map_smul]
  change _ = _ - _ • (conj z.1 • currentDerivative M z 0 + conj z.2 • currentDerivative M z 1)
  module

theorem Compose.mixed_degree
    (G : ∀ t, ∀ ht : 0 < t, D1.RealSmears M q.cut ht.le)
    (same : ∀ t, ∀ ht : 0 < t, (G t ht).trans = m.tr t ∧ (G t ht).read = read t)
    (cov : formCovariant s T read (vectorCurrent M) (fun h w => spinTest h w)) (hz : direction z 0 = 1)
    (w : rayWeightLaw q T (rayAxis z) z) :
    D1.mix (bar z) (mixedVector M z) ∈ weightSpace s T (rayAxis z) read 2 := by
  have h₁ := (chiral_degrees G same hz w (p:=true) (null_odd M z)
    (diag_degree G same cov hz w)).1
  have h₂ := light_degree G same hz w (current_even M _) (vector_null_degree cov hz)
  rw [show (3:ℝ)/2+1/2 = 2 by norm_num] at h₁
  rw [show (1:ℝ)+1 = 2 by norm_num] at h₂
  rw [mixed_contraction]
  exact Submodule.sub_mem _ (Submodule.smul_mem _ _ h₁) (Submodule.smul_mem _ _ h₂)

theorem Compose.primitive_degree
    (G : ∀ t, ∀ ht : 0 < t, D1.RealSmears M q.cut ht.le)
    (same : ∀ t, ∀ ht : 0 < t, (G t ht).trans = m.tr t ∧ (G t ht).read = read t)
    (cov : formCovariant s T read (vectorCurrent M) (fun h w => spinTest h w)) (quartic : formCovariant s T read (fun z => B (fourDotted z)) pullSpinor)
    (p : Probe L) (w : rayWeightLaw q T (rayAxis p.spinor) p.spinor) :
    primitiveVector M B p.spinor (coordinates p.w) ∈ weightSpace s T (rayAxis p.spinor) read 2 := by
  let U := weightSpace s T (rayAxis p.spinor) read 2
  obtain ⟨c,h,k⟩ := transverse_aligned p
  have hb := quartic_degree quartic p.normalized.1
  have hm := U.smul_mem c (mixed_degree G same cov p.normalized.1 w)
  rw [primitiveVector,primitiveRow,primitiveRow,h,k,add_add_add_comm]
  refine U.add_mem (U.add_mem (U.smul_mem _ (U.smul_mem _ hb))
    (U.smul_mem _ (U.smul_mem _ hb))) ?_
  simpa only [D1.mix,bar,smul_add,smul_smul] using hm

#print axioms XuGap.Compose.chart_current_degree
#print axioms XuGap.Compose.mixed_contraction
#print axioms XuGap.Compose.mixed_degree
#print axioms XuGap.Compose.primitive_degree
end XuGap
