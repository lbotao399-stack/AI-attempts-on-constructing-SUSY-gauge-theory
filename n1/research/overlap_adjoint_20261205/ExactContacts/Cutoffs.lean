import GoT.Lib.Band

/-!
# Countably many nonnegative majorants

The support of a majorant can be confined to any prescribed open
neighbourhood. The choice of the majorant is independent of both
lattice axes. No bound on a family of distributions is used.
-/

noncomputable section
open TopologicalSpace GoT
open scoped ComplexOrder
namespace ExactContacts.Marked

abbrev Base := ↥(countableBasis E4)
abbrev Regions := Finset Base

def region (I : Regions) := ⋃ U ∈ I, (U : Set E4)

theorem region_open (I : Regions) : IsOpen (region I) :=
  isOpen_biUnion fun U _ => isOpen_of_mem_countableBasis U.property

theorem between {K W : Set E4} (a : IsCompact K) (b : IsOpen W) (c : K ⊆ W) :
    ∃ I : Regions, K ⊆ region I ∧ region I ⊆ W := by
  classical
  let J := {U : Base // U.val ⊆ W}
  let A : J → Set E4 := fun U => U.val.val
  have p : K ⊆ ⋃ U, A U := by
    intro x hx
    obtain ⟨V,h,y,t⟩ := (isBasis_countableBasis E4).isOpen_iff.mp b x (c hx)
    exact Set.mem_iUnion.mpr ⟨⟨⟨V,h⟩,t⟩,y⟩
  obtain ⟨F,e⟩ := a.elim_finite_subcover A
    (fun U => isOpen_of_mem_countableBasis U.val.property) p
  refine ⟨F.image Subtype.val,fun x h => ?_,fun x h => ?_⟩
  · obtain ⟨U,u,v⟩ := Set.mem_iUnion₂.mp (e h)
    exact Set.mem_iUnion₂.mpr ⟨U.val,Finset.mem_image_of_mem _ u,v⟩
  obtain ⟨U,u,v⟩ := Set.mem_iUnion₂.mp h
  obtain ⟨V,_,rfl⟩ := Finset.mem_image.mp u
  exact V.property v

abbrev Window := {I : Regions × Regions //
  IsCompact (closure (region I.1)) ∧ closure (region I.1) ⊆ region I.2}

abbrev Index := Window × ℕ

instance : Countable Index := by
  letI : Countable Base := (countable_countableBasis E4).to_subtype
  unfold Index Window Regions
  infer_instance

def cutoff (j : Index) : Test :=
  (j.2 : ℂ) • (Band.exists_cutoff j.1.property.1 (region_open _) j.1.property.2).choose

theorem cutoff_spec (j : Index) :
    HasCompactSupport (cutoff j) ∧ tsupport (cutoff j) ⊆ region j.1.val.2 ∧
    (∀ x, 0 ≤ cutoff j x) ∧ ∀ x ∈ region j.1.val.1, cutoff j x = j.2 := by
  obtain ⟨h,s,o,r⟩ := (Band.exists_cutoff j.1.property.1 (region_open _) j.1.property.2).choose_spec
  have sub := tsupport_smul_subset_right (fun _ : E4 => (j.2 : ℂ))
    (Band.exists_cutoff j.1.property.1 (region_open _) j.1.property.2).choose
  refine ⟨h.isCompact.of_isClosed_subset (isClosed_tsupport _) sub,sub.trans s,?_,?_⟩
  · intro x
    obtain ⟨z,p,_,e⟩ := r x
    simp only [cutoff,SchwartzMap.smul_apply,smul_eq_mul,e]
    exact mul_nonneg (Nat.cast_nonneg _) (Complex.nonneg_iff.mpr ⟨p,rfl⟩)
  intro x hx
  have v := (eventually_nhdsSet_iff_forall.mp o x (subset_closure hx)).self_of_nhds
  simp [cutoff,v]

theorem majorant (f : Test) (h : HasCompactSupport f) {W : Set E4}
    (b : IsOpen W) (c : tsupport f ⊆ W) :
    ∃ j : Index, tsupport (cutoff j) ⊆ W ∧ ∀ x, ‖f x‖ ≤ (cutoff j x).re := by
  obtain ⟨A,k,s,u⟩ := exists_compact_between h.isCompact b c
  obtain ⟨I,t,p⟩ := between h.isCompact isOpen_interior s
  obtain ⟨J,e,v⟩ := between k b u
  have q := closure_minimal (p.trans interior_subset) k.isClosed
  obtain ⟨m,w⟩ := exists_nat_gt (SchwartzMap.seminorm ℂ 0 0 f)
  let j : Index := (⟨(I,J),k.of_isClosed_subset isClosed_closure q,q.trans e⟩,m)
  obtain ⟨_,r,z,y⟩ := cutoff_spec j
  refine ⟨j,r.trans v,fun x => ?_⟩
  by_cases a : f x = 0
  · rw [a,norm_zero]
    exact (Complex.nonneg_iff.mp (z x)).1
  rw [y x (t (subset_tsupport f a)),Complex.natCast_re]
  exact (SchwartzMap.norm_le_seminorm ℂ f x).trans w.le

end ExactContacts.Marked
