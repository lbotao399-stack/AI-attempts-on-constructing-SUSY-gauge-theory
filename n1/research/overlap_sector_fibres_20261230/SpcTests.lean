import SpcCoordinates
import SpcTail
import SpcClaim

/-! The recorded coordinates recover the Schwartz topology, including the tails. -/
noncomputable section
open Set Filter Topology TopologicalSpace
open scoped ContDiff SchwartzMap
open GoT
namespace SectorSeparable

theorem coordinates_inducing : Topology.IsInducing coordinates := by
  apply Topology.isInducing_iff_nhds.mpr
  intro g
  refine le_antisymm (coordinates_continuous.continuousAt.tendsto.le_comap) ?_
  let l := comap coordinates (𝓝 (coordinates g))
  have hh : Tendsto coordinates l (𝓝 (coordinates g)) := tendsto_comap
  suffices Tendsto id l (𝓝 g) from by simpa only [Tendsto, Filter.map_id] using this
  apply ((schwartz_withSeminorms ℂ E4 ℂ).tendsto_nhds id g).mpr
  rintro ⟨k,n⟩ ε he
  let C := SchwartzMap.seminorm ℂ (k+1) n g
  obtain ⟨r,hr⟩ := exists_nat_gt ((C+1+C)/(ε/2))
  have large := ((div_lt_iff₀ (half_pos he)).mp hr).le
  letI := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : E4) (r : ℝ))
  have u : Tendsto (fun f : Test => SchwartzMap.seminorm ℂ (k+1) n f) l (𝓝 C) :=
    (tendsto_pi_nhds.mp hh (r,k+1,n)).fst_nhds
  have v : Tendsto (jet r k n) l (𝓝 (jet r k n g)) := (tendsto_pi_nhds.mp hh (r,k,n)).snd_nhds
  have small := (Metric.tendsto_nhds (u := jet r k n) (a := jet r k n g) (f := l)).mp v
  filter_upwards [u.eventually (gt_mem_nhds (show C < C+1 by linarith)),small _ (half_pos he)]
    with f hq hs
  exact (seminorm_le r k n f g (half_pos he)
    ((add_le_add_right hq.le C).trans large) hs).trans_lt (half_lt_self he)

theorem test_second : SecondCountableTopology Test := by
  letI := coordinates_second
  exact coordinates_inducing.secondCountableTopology

theorem tests : TestsClaim := by
  letI := test_second
  let D := {f : Test | HasCompactSupport f}
  obtain ⟨u,hu,hd⟩ := exists_countable_dense D
  refine ⟨test_second,Subtype.val '' u,hu.image _,?_,?_⟩
  · rintro _ ⟨x,_,rfl⟩
    exact x.property
  intro f hf
  exact map_mem_closure (continuous_subtype_val (p := (· ∈ D))) (hd ⟨f,hf⟩) (mapsTo_image _ _)

#print axioms SectorSeparable.coordinates_inducing
#print axioms SectorSeparable.test_second
#print axioms SectorSeparable.tests
end SectorSeparable
