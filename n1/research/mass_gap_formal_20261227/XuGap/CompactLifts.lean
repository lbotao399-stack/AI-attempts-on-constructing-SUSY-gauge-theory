import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Algebra.Group.Pointwise
import Mathlib.MeasureTheory.Measure.Haar.Basic

/-!
# Compact images give local lifts in arbitrarily small translates

The target family may be a proper subspace of the image. This avoids
putting a topology on a separate group of covering transformations.
-/
noncomputable section
open MeasureTheory Filter Topology Set TopologicalSpace
open scoped Pointwise
namespace XuGap
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SigmaCompactSpace G]
    {X : Type*} [TopologicalSpace X] [BaireSpace X] [Nonempty X]
    {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {A : G → Y} {f : X → Y}


theorem compact_lift_patch (ha : Continuous A) (hf : Continuous f)
    (hs : ∀ x, ∃ g, A g = f x) {U : Set G} (hu : U ∈ 𝓝 1) :
    ∃ x g, A g = f x ∧ ∀ᶠ y in 𝓝 x, ∃ h, A h = f y ∧ g⁻¹ * h ∈ U := by
  obtain ⟨V,hv,hc,hi,hm⟩ := exists_closed_nhds_one_inv_eq_mul_subset hu
  obtain ⟨s,hs',he⟩ : ∃ s : Set G, s.Countable ∧ ⋃ g ∈ s, g • V = univ :=
    countable_cover_nhds_of_sigmaCompact fun _ => by simpa
  haveI := hs'.to_subtype
  let K := fun i : ℕ × s => compactCovering G i.1 ∩ i.2.val • V
  let C := fun i => f ⁻¹' (A '' K i)
  have cl (i : ℕ × s) : IsClosed (C i) := by
    have k : IsCompact (K i) :=
      (isCompact_compactCovering G i.1).inter_right (hc.smul i.2.val)
    exact (k.image ha).isClosed.preimage hf
  have cov : (⋃ i, C i) = univ := by
    apply eq_univ_iff_forall.mpr
    intro x
    obtain ⟨g,hg⟩ := hs x
    obtain ⟨n,hn⟩ := exists_mem_compactCovering g
    obtain ⟨a,ah,ag⟩ := exists_set_mem_of_union_eq_top s _ he g
    exact mem_iUnion.mpr ⟨(n,⟨a,ah⟩),g,⟨hn,ag⟩,hg⟩
  obtain ⟨i,x,hx⟩ := nonempty_interior_of_iUnion_of_closed cl cov
  obtain ⟨g,hg,eqg⟩ := (show x ∈ C i from interior_subset hx)
  refine ⟨x,g,eqg,?_⟩
  filter_upwards [mem_interior_iff_mem_nhds.mp hx] with y hy
  obtain ⟨h,hh,eqh⟩ := (show f y ∈ A '' K i from hy)
  refine ⟨h,eqh,?_⟩
  obtain ⟨a,hav,ea⟩ := Set.mem_smul_set.mp hg.2
  obtain ⟨b,hbv,eb⟩ := Set.mem_smul_set.mp hh.2
  rw [← ea,← eb,smul_eq_mul,smul_eq_mul,mul_inv_rev, mul_assoc,inv_mul_cancel_left]
  apply hm
  exact Set.mul_mem_mul (show a⁻¹ ∈ V by rw [← hi,Set.mem_inv,inv_inv]; exact hav) hbv

#print axioms XuGap.compact_lift_patch

end XuGap
