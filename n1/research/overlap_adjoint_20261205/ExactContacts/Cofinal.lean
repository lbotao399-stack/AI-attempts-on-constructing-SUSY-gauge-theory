import ExactContacts.Cutoffs
import ExactContacts.Contributions

/-! # A countable family cofinal among separated pairs on the cover -/

noncomputable section
open scoped ComplexOrder
open GoT LatticeGap.Xi
namespace ExactContacts.Marked

variable {d : ℝ}

abbrev Probes (d : ℝ) := {j : Index × Index // SepP d [cutoff j.1,cutoff j.2]}

def left (j : Probes d) := cutoff j.val.1
def right (j : Probes d) := cutoff j.val.2

theorem probes (j : Probes d) : Profiles d (left j) (right j) :=
  ⟨j.property,(cutoff_spec j.val.1).2.2.1,(cutoff_spec j.val.2).2.2.1⟩

theorem cofinal (u : IsOpen (cube d)) (v : IsOpen {p : E4 × E4 | Apart d p.1 p.2})
    {f g : Test} (h : SepP d [f,g]) :
    ∃ j : Probes d, (∀ x, ‖f x‖ ≤ (left j x).re) ∧ (∀ y, ‖g y‖ ≤ (right j y).re) := by
  obtain ⟨⟨a,b⟩,⟨c,e⟩,s⟩ : (HasCompactSupport f ∧ tsupport f ⊆ cube d) ∧
      (HasCompactSupport g ∧ tsupport g ⊆ cube d) ∧
      ∀ x ∈ tsupport f, ∀ y ∈ tsupport g, Apart d x y := by
    exact ⟨h.1 _ (by simp),h.1 _ (by simp),(List.pairwise_cons.mp h.2).1 _ (by simp)⟩
  obtain ⟨U,V,o,p,q,r,t⟩ := generalized_tube_lemma a.isCompact c.isCompact v
    (fun z m => s z.1 m.1 z.2 m.2)
  obtain ⟨i,w,F⟩ := majorant f a (o.inter u) (Set.subset_inter q b)
  obtain ⟨k,y,G⟩ := majorant g c (p.inter u) (Set.subset_inter r e)
  have sep : SepP d [cutoff i,cutoff k] := by
    refine ⟨?_,List.pairwise_cons.mpr ⟨?_,by simp⟩⟩
    · intro z hz
      rw [List.mem_cons,List.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact ⟨(cutoff_spec _).1, w.trans Set.inter_subset_right⟩
      exact ⟨(cutoff_spec _).1, y.trans Set.inter_subset_right⟩
    intro z hz
    rw [List.mem_singleton] at hz
    subst z
    exact fun x hx z hz => t (Set.mk_mem_prod (w hx).1 (y hz).1)
  exact ⟨⟨(i,k),sep⟩,F,G⟩

end ExactContacts.Marked
