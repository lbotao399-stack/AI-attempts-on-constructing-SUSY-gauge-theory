import ExactContacts.Atoms
import ExactContacts.Cofinal
import LatticeDag.Split.Fields.PLimits

/-!
# Compact regions separated on the torus

Separation includes all translates, and both supports must lie
strictly inside the physical double cover.
-/

noncomputable section
open GoT LatticeGap LatticeGap.Xi LatticeDag.Split
open scoped ComplexOrder
namespace ExactContacts.Marked

def interiorPairs (d : ℝ) : Set (E4 × E4) :=
  (cube d ×ˢ cube d) ∩ {p | Apart d p.1 p.2}

theorem open_pairs {d : ℝ} (p : 0 < d) : IsOpen (interiorPairs d) :=
  ((isOpen_cube d).prod (isOpen_cube d)).inter (isOpen_apart p)

structure Separated (d : ℝ) (K L : Set E4) : Prop where
  first : IsCompact K
  second : IsCompact L
  first_in : K ⊆ cube d
  second_in : L ⊆ cube d
  apart : ∀ x ∈ K, ∀ y ∈ L, Apart d x y

variable {d : ℝ} {K L : Set E4} {f g : Test}

theorem Separated.inside (h : Separated d K L) : K ×ˢ L ⊆ interiorPairs d :=
  fun _ t => ⟨⟨h.first_in t.1,h.second_in t.2⟩,h.apart _ t.1 _ t.2⟩

theorem Separated.tests (h : Separated d K L) (a : tsupport f ⊆ K)
    (b : tsupport g ⊆ L) : SepP d [f,g] := by
  refine ⟨?_,List.pairwise_cons.mpr ⟨?_,by simp⟩⟩
  · intro z hz
    rw [List.mem_cons,List.mem_singleton] at hz
    rcases hz with rfl|rfl
    · exact ⟨h.first.of_isClosed_subset (isClosed_tsupport _) a,a.trans h.first_in⟩
    exact ⟨h.second.of_isClosed_subset (isClosed_tsupport _) b,b.trans h.second_in⟩
  intro z hz
  rw [List.mem_singleton] at hz
  subst z
  exact fun x u y v => h.apart x (a u) y (b v)

theorem separated_of_tests (h : SepP d [f,g]) : Separated d (tsupport f) (tsupport g) :=
  ⟨(h.1 f (by simp)).1.isCompact,(h.1 g (by simp)).1.isCompact,
    (h.1 f (by simp)).2,(h.1 g (by simp)).2,(List.pairwise_cons.mp h.2).1 _ (by simp)⟩

theorem plateau {U : Set E4} (a : IsCompact K) (b : IsOpen U) (c : K ⊆ U) :
    ∃ f : Test, HasCompactSupport f ∧ tsupport f ⊆ U ∧
      (∀ x ∈ K, f x = 1) ∧ (∀ x, 0 ≤ f x ∧ (f x).re ≤ 1) := by
  obtain ⟨f,h,p,l,t⟩ := Band.exists_cutoff a b c
  refine ⟨f,h,p,fun x hx => (eventually_nhdsSet_iff_forall.mp l x hx).self_of_nhds,?_⟩
  intro x
  obtain ⟨z,u,v,e⟩ := t x
  rw [e]
  exact ⟨Complex.nonneg_iff.mpr ⟨u,rfl⟩,v⟩

theorem Separated.enlarge (p : 0 < d) (h : Separated d K L) :
    ∃ f g : Test, Profiles d f g ∧ (∀ x ∈ K, f x = 1) ∧ (∀ y ∈ L, g y = 1) ∧
      (∀ x, (f x).re ≤ 1) ∧ ∀ y, (g y).re ≤ 1 := by
  obtain ⟨U,V,a,b,c,e,q⟩ := generalized_tube_lemma h.first h.second (isOpen_apart p)
    (fun _ m => h.apart _ m.1 _ m.2)
  obtain ⟨f,s,t,i,j⟩ := plateau h.first (a.inter (isOpen_cube _)) (Set.subset_inter c h.first_in)
  obtain ⟨g,u,v,w,z⟩ := plateau h.second (b.inter (isOpen_cube _)) (Set.subset_inter e h.second_in)
  have r : Separated d (tsupport f) (tsupport g) :=
    ⟨s.isCompact,u.isCompact,t.trans Set.inter_subset_right,v.trans Set.inter_subset_right,
      fun _ l _ m => q (Set.mk_mem_prod (t l).1 (v m).1)⟩
  exact ⟨f,g,⟨r.tests Set.Subset.rfl Set.Subset.rfl,fun x => (j x).1,fun y => (z y).1⟩,
    i,w,fun x => (j x).2,fun y => (z y).2⟩

end ExactContacts.Marked
