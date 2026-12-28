import XuGap.FinitePart
import Mathlib.LinearAlgebra.Projection
import Mathlib.Analysis.Normed.Module.FiniteDimension

open Filter Topology
open scoped BigOperators

namespace XuGap

theorem actualFinitePart_eventuallyEq (F : FinitePart) {f g : ℝ → ℂ}
    (h : f =ᶠ[atTop] g) : F.value f = F.value g := by
  have e : Tendsto (f - g) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    exact h.mono (fun t ht => by simp [ht])
  have z := F.limit e
  rw [map_sub, sub_eq_zero] at z
  exact z

theorem actualFinitePart_image {U V ι : Type*} [AddCommGroup U] [Module ℂ U]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (F : FinitePart) (q : U →ₗ[ℂ] V) (s : Finset ι)
    (c : ι → ℝ → ℂ) (A : ι → V) (v : V) (Y : ℝ → U)
    (h : Tendsto (fun t => (∑ i ∈ s, c i t • A i) - v - q (Y t)) atTop (𝓝 0)) :
    ∃ y, q y = (∑ i ∈ s, F.value (c i) • A i) - v := by
  obtain ⟨p, hp⟩ := (LinearMap.range q).exists_isCompl
  let P := Submodule.linearProjOfIsCompl p (LinearMap.range q) hp.symm
  let π : V →L[ℂ] p := P.toContinuousLinearMap
  have hq (y : U) : π (q y) = 0 :=
    Submodule.linearProjOfIsCompl_apply_right' hp.symm _ ⟨y, rfl⟩
  have hlim : Tendsto (fun t => π ((∑ i ∈ s, c i t • A i) - v)) atTop (𝓝 0) := by
    have e := (π.continuous.tendsto (0 : V)).comp h
    simpa [Function.comp_def, map_sub, hq] using e
  have hv : F.HasValue (fun t => (∑ i ∈ s, c i t • A i) - v)
      ((∑ i ∈ s, F.value (c i) • A i) - v) := by
    simpa only [sub_eq_add_neg] using (F.expansion s c A).add (F.constant (-v))
  have hz := (hv.map π).unique (F.of_limit hlim)
  exact (Submodule.linearProjOfIsCompl_apply_eq_zero_iff hp.symm).mp hz

#print axioms XuGap.actualFinitePart_eventuallyEq
#print axioms XuGap.actualFinitePart_image

end XuGap
