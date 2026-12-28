import LocalBounds.RayAxis
import LocalBounds.TimeMargin

/-!
The actual spin lift used by the two columns fixes the two displaced
centres. No independent orthogonality or transformed centres enter.
-/
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix MatrixGroups ComplexConjugate InnerProductSpace
namespace XuGap
open Spectral Compose UniformGradient
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5000

attribute [local instance] spinTopology spinSpace spinT2 spinCompact
  spinCountable spinContinuous spinBorel spinMeasMul

variable {L : Finset UniformGradient.Chart} {z : UniformGradient.Z} {e : ℝ}


theorem Compose.axis_orthogonal (p : Probe L) :
    ⟪rayAxis p.spinor,(Spectral.split (coordinates p.w)).2⟫_ℝ = 0 := by
  have h := p.normalized.2.1
  rw [real_pairing,Complex.ofReal_eq_zero,Fin.sum_univ_succ,p.spatial,mul_zero,zero_add] at h
  rw [real_inner_comm,PiLp.inner_apply]
  exact h

theorem Compose.axis_fixed (p : Probe L) (he : 0 < e) :
    spinTest (spinBoost (rayAxis p.spinor) e) (coordinates p.w) = coordinates p.w := by
  let v := Spectral.split (coordinates p.w)
  have hz : v.1 = 0 := p.spatial
  have ho : ⟪rayAxis p.spinor,v.2⟫_ℝ = 0 := axis_orthogonal p
  have hb : Spectral.boost (rayAxis p.spinor) e v = v := by
    apply Prod.ext <;> simp [Spectral.boost,hz,ho]
  have h := spin_boost_test (probe_axis p) he v
  rw [hb] at h
  have hv : merge v = coordinates p.w := merge_split _
  rwa [hv] at h

theorem Compose.axis_centres (p : Probe L) (he : 0 < e) (r : ℝ) (i : Bool) :
    spinTest (spinBoost (rayAxis p.spinor) e) (sitePosition p.w r i) = sitePosition p.w r i := by
  cases i <;> simp [sitePosition,map_neg,map_smul,axis_fixed p he]

#print axioms XuGap.Compose.axis_orthogonal
#print axioms XuGap.Compose.axis_fixed
#print axioms XuGap.Compose.axis_centres
end XuGap
