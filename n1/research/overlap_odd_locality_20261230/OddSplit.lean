import BalanceMixed
import GoT.Lib.Band

/-!
# Splitting compact Schwartz tests over an open cover
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix
open GoT GoT.Theory LocalStress
namespace OddLocal
variable {T : Theory}

open Set Filter Topology

theorem open_split (f : Test) (c : HasCompactSupport f) (U V : Set E4)
    (o : IsOpen U) (p : IsOpen V) (h : tsupport f ⊆ U ∪ V) :
    ∃ g k : Test, f = g+k ∧ HasCompactSupport g ∧ HasCompactSupport k ∧
      tsupport g ⊆ U ∧ tsupport k ⊆ V := by
  have i : tsupport f ∩ Vᶜ ⊆ U := fun _ hx => (h hx.1).resolve_right hx.2
  obtain ⟨χ, _, j, n, _⟩ := Band.exists_cutoff (IsCompact.inter_right c p.isClosed_compl) o i
  let g : Test := SchwartzMap.smulLeftCLM ℂ (⇑χ) f
  have e : (⇑g) = fun x => χ x * f x := by
    ext x
    exact SchwartzMap.smulLeftCLM_apply_apply χ.hasTemperateGrowth f x
  have r : tsupport g ⊆ tsupport f := by rw [e]; exact tsupport_mul_subset_right
  have k : tsupport (f-g) ⊆ tsupport f := by
    apply closure_minimal _ (isClosed_tsupport _)
    intro x hx
    by_contra xx
    exact hx (by simp only [SchwartzMap.sub_apply, image_eq_zero_of_nmem_tsupport xx,
      image_eq_zero_of_nmem_tsupport (show x ∉ tsupport g from fun y => xx (r y)), sub_zero])
  refine ⟨g,f-g,(add_sub_cancel _ _).symm, IsCompact.of_isClosed_subset c
    (isClosed_tsupport _) r, IsCompact.of_isClosed_subset c (isClosed_tsupport _) k, ?_, ?_⟩
  · rw [e]
    exact (tsupport_mul_subset_left.trans j)
  · intro x hx
    by_contra v
    have atx := n.filter_mono (nhds_le_nhdsSet (show x ∈ tsupport f ∩ Vᶜ from ⟨k hx,v⟩))
    have sub : (Function.support (⇑(f-g)))ᶜ ∈ 𝓝 x := by
      filter_upwards [atx] with y hy
      change ¬ (f-g) y ≠ 0
      simp [congrFun e y, hy]
    exact (mem_closure_iff_frequently.mp hx) sub

theorem glue (P : Test → Prop) (p0 : P 0) (padd : ∀ f g, P f → P g → P (f+g))
    {K : Set E4} (c : IsCompact K)
    (h : ∀ x ∈ K, ∃ U : Set E4, IsOpen U ∧ x ∈ U ∧
      ∀ f : Test, HasCompactSupport f → tsupport f ⊆ U → P f) :
    ∃ U : Set E4, IsOpen U ∧ K ⊆ U ∧
      ∀ f : Test, HasCompactSupport f → tsupport f ⊆ U → P f := by
  refine c.induction_on (p := fun K => ∃ U : Set E4, IsOpen U ∧ K ⊆ U ∧
    ∀ f : Test, HasCompactSupport f → tsupport f ⊆ U → P f) ?_ ?_ ?_ ?_
  ·
    refine ⟨∅, isOpen_empty, subset_rfl, fun f _ hf => ?_⟩
    have hw := tsupport_eq_empty_iff.mp (Set.eq_empty_of_subset_empty hf)
    have z : f = 0 := by ext x; exact congrFun hw x
    rwa [z]
  · intro _ _ i a
    obtain ⟨U,o,k,r⟩ := a
    exact ⟨U,o,i.trans k,r⟩
  · intro _ _ a b
    obtain ⟨U,o,k,r⟩ := a
    obtain ⟨V,p,j,l⟩ := b
    refine ⟨U ∪ V,o.union p,union_subset_union k j,fun f cf hf => ?_⟩
    obtain ⟨g,m,rfl,eg,em,ig,im⟩ := open_split f cf U V o p hf
    exact padd g m (r g eg ig) (l m em im)
  · intro x hx
    obtain ⟨U,o,k,r⟩ := h x hx
    exact ⟨U,mem_nhdsWithin_of_mem_nhds (o.mem_nhds k),U,o,subset_rfl,r⟩

#print axioms OddLocal.open_split
#print axioms OddLocal.glue
end OddLocal
