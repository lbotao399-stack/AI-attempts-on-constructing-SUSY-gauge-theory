import TracePower
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-!
# Smooth diagonal matrix elements suffice on the actual sector

The finite space is chosen before taking any limit. Polarization
is applied only to its annihilator. No bound uniform in the two
external vectors is assumed.
-/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits
open Compose UniformGradient
open Continuum (Sector)

set_option maxHeartbeats 1850000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} (s : Sector D)

include s in
theorem smooth_diagonal {A : Op H} (h : ∀ x : D, ⟪(x:H),A x⟫_ℂ = 0) : A = 0 := by
  have d : DenseRange (fun x : D => (x:H)) := by
    intro z
    exact mem_closure_of_tendsto (s.exhaust z)
      (Eventually.of_forall fun n => ⟨⟨_,s.cut.domain n (Nat.cast_nonneg _) z⟩,rfl⟩)
  have all : (fun x : H => ⟪x,A x⟫_ℂ) = (fun _ => 0) :=
    d.equalizer (continuous_id.inner A.continuous) continuous_const (funext h)
  have eq := (inner_map_self_eq_zero A.toLinearMap).mp (fun x => by
    change ⟪A x,x⟫_ℂ = 0
    rw [← inner_conj_symm, show ⟪x,A x⟫_ℂ = 0 from congrFun all x,map_zero])
  exact ContinuousLinearMap.ext (fun x => LinearMap.congr_fun eq x)

include s in
theorem diagonal_limit {u : ℝ → Op H} (a : finite_terms u)
    (h : ∀ x : D, Tendsto (fun t => ⟪(x:H),u t x⟫_ℂ) atTop (𝓝 0)) :
    Tendsto u atTop (𝓝 0) := by
  obtain ⟨U,hU,v,hv,rem⟩ := a
  let w : ℝ → U := fun t => ⟨v t,hv t⟩
  have hw : Tendsto w atTop (𝓝 0) := by
    apply finite_test_limit
    intro z hz
    apply Subtype.ext
    apply smooth_diagonal s
    intro x
    let L := (innerSL ℂ (x:H)).comp (ContinuousLinearMap.apply ℂ H (x:H))
    have av : Tendsto (fun t => L (v t)) atTop (𝓝 0) := by
      have d : Tendsto (fun t => L (u t)) atTop (𝓝 0) := h x
      have dr : Tendsto (fun t => L (u t - v t)) atTop (𝓝 0) :=
        norm_vector_limit rem x x
      simpa only [map_sub,sub_sub_cancel,sub_zero] using d.sub dr
    exact hz (L.toLinearMap.comp U.subtype) av
  have hv' : Tendsto v atTop (𝓝 0) := continuous_subtype_val.continuousAt.tendsto.comp hw
  simpa only [sub_add_cancel,add_zero] using rem.add hv'

#print axioms XuGap.EnergyUnits.smooth_diagonal
#print axioms XuGap.EnergyUnits.diagonal_limit

end EnergyUnits
end XuGap
