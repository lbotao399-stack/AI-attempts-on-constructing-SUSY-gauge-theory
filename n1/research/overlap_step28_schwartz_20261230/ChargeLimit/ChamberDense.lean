import ChargeLimit.ChamberCover
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional

/-! Compact-set jet embedding as in Countable, now for tests in
arbitrarily many slots. The support margin is kept throughout the
approximation. In particular no tensor approximation crosses a time wall. -/
noncomputable section
open Paper Filter Set TopologicalSpace
open scoped Topology ContDiff SchwartzMap
namespace ChargeLimit.Ordered

theorem local_dense (k n : ℕ) : ∃ u : ℕ → localTests k n, DenseRange u := by
  let E := Points k
  let K := panel k n
  let D := localTests k n
  let F := fun j : ℕ => (E [×j]→L[ℝ] ℂ)
  letI : CompactSpace K := isCompact_iff_compactSpace.mp (panel_compact k n)
  haveI : ∀ j : ℕ, FiniteDimensional ℝ (F j) := fun j =>
    Module.Finite.of_injective (ContinuousMultilinearMap.toMultilinearMapLinear :
      (E [×j]→L[ℝ] ℂ) →ₗ[ℝ] MultilinearMap ℝ (fun _ : Fin j => E) ℂ)
      ContinuousMultilinearMap.toMultilinearMap_injective
  haveI : ∀ j : ℕ, ProperSpace (F j) := fun _ => FiniteDimensional.proper ℝ _
  haveI : ∀ j : ℕ, SecondCountableTopology (F j) := fun _ => inferInstance
  let J : D → ∀ j : ℕ, C(K, F j) := fun f j =>
    ⟨fun x => iteratedFDeriv ℝ j f.val x,
      ((f.val.smooth ⊤).continuous_iteratedFDeriv (by exact_mod_cast le_top)).comp
        continuous_subtype_val⟩
  obtain ⟨M,hM⟩ := (panel_compact k n).exists_bound_of_continuousOn (f:=id) continuousOn_id
  letI : TopologicalSpace D := TopologicalSpace.induced J inferInstance
  letI : SecondCountableTopology D := TopologicalSpace.secondCountableTopology_induced _ _ J
  have hJ : Continuous J := continuous_induced_dom
  have hv : Continuous (fun d : D => d.val) := by
    rw [continuous_iff_continuousAt]
    intro f
    rw [ContinuousAt,(schwartz_withSeminorms ℂ E ℂ).tendsto_nhds]
    rintro ⟨i,j⟩ ε hε
    have hc : Continuous fun d : D => |M|^i * dist (J d j) (J f j) :=
      continuous_const.mul (((continuous_apply j).comp hJ).dist continuous_const)
    filter_upwards [hc.continuousAt (x:=f) |>.eventually (gt_mem_nhds
      (show |M|^i * dist (J f j) (J f j) < ε by simpa using hε))] with d hd
    refine lt_of_le_of_lt ?_ hd
    refine SchwartzMap.seminorm_le_bound ℂ i j _ (by positivity) fun x => ?_
    have hs : iteratedFDeriv ℝ j (d.val-f.val) x =
        iteratedFDeriv ℝ j d.val x - iteratedFDeriv ℝ j f.val x :=
      iteratedFDeriv_sub_apply (d.val.smooth _).contDiffAt (f.val.smooth _).contDiffAt
    rw [hs]
    by_cases hx : x ∈ K
    · have hn : ‖x‖ ≤ |M| := (hM _ hx).trans (le_abs_self M)
      rw [← dist_eq_norm]
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hn _)
        (ContinuousMap.dist_apply_le_dist (f:=J d j) (g:=J f j) ⟨x,hx⟩)
        dist_nonneg (by positivity)
    · have hz (g : D) : iteratedFDeriv ℝ j g.val x = 0 := by
        by_contra h
        exact hx ((local_support.mp g.property) (support_iteratedFDeriv_subset (𝕜:=ℝ) j
          (Function.mem_support.mpr h)))
      rw [hz d,hz f,sub_self,norm_zero,mul_zero]
      positivity
  obtain ⟨u,hu⟩ := TopologicalSpace.exists_dense_seq D
  refine ⟨u,fun f => ?_⟩
  rw [closure_subtype]
  exact image_closure_subset_closure_image hv ⟨f,hu f,rfl⟩

def sampleAt (k n : ℕ) := (local_dense k n).choose

theorem sample_dense (k n : ℕ) : DenseRange (sampleAt k n) := (local_dense k n).choose_spec

end ChargeLimit.Ordered
