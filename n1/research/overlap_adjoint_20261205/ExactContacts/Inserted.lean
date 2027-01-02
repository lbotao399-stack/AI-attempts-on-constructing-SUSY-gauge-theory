import ExactContacts.OrderedP
import Recon.Stmt.NullP

/-!
# Differential relations inside the two products

The rotation of the labels by one is forced by the original
site chart. There is no such rotation of the test's actual
space-time coordinate in the inserted relation.
-/

noncomputable section
open Filter GoT LatticeGap LatticeGap.Xi LatticeDag.Xi
namespace ExactContacts

theorem dirs_profile (γ : List (Fin 4)) (f : Test) :
    Recon.dirs γ f = profile (γ.map (·-1)) f := by
  induction γ with
  | nil => rfl
  | cons μ l e =>
    simp only [Recon.dirs,profile,List.map_cons,List.foldr_cons,sub_add_cancel]
    exact congrArg (partialT μ) e

theorem dirs_supported (γ : List (Fin 4)) (f : Test) :
    tsupport (Recon.dirs γ f) ⊆ tsupport f := by
  rw [dirs_profile]
  exact LatticeMove.profile_supp _ _

theorem inside_insertion {d : ℝ} {w v : Xi.Word Label} {f : Test}
    (h : SepP d (Xi.tests w ++ f :: Xi.tests v)) (u : Label × List (Fin 4)) :
    ∀ g ∈ Xi.tests (w ++ (u.1,Recon.dirs u.2 f) :: v), tsupport g ⊆ cube d := by
  intro g a
  simp only [Xi.tests,List.map_append,List.map_cons,List.mem_append,List.mem_cons] at a
  rcases a with a|rfl|a
  · exact (h.1 _ (List.mem_append_left _ a)).2
  · exact (dirs_supported _ _).trans (h.1 _ (List.mem_append_right _ (List.mem_cons_self ..))).2
  exact (h.1 _ (List.mem_append_right _ (List.mem_cons_of_mem _ a))).2

def relationAt (F : ℕ → ℕ → Xi.Word Label → ℂ) (d : List (Label × List (Fin 4)))
    (w v : Xi.Word Label) (f : Test) (i N : ℕ) :=
  (d.map fun u => F i N (w ++ (u.1,Recon.dirs u.2 f) :: v)).sum

namespace Seed

variable {tr : Trajectory} (s : Seed tr) (l : Selection (ordinary s.ordered) → Mixture)
  (p : Profiles s.small) (r : ℕ) (d : List (Label × List (Fin 4)))
  (w v : Xi.Word Label) (f : Test)

theorem relation_zero :
    relationAt (corr0 (s.auxiliary l p)) d w v f =
      relationAt (s.word0 l r) d w v f := by
  funext i N
  exact congrArg List.sum (List.map_congr_left fun _ _ => s.corr_zero l p r i N _)

theorem relation_periodic (z : SepP s.small.d (Xi.tests w ++ f :: Xi.tests v))
    {i : ℕ} (h : 2*s.small.d ≤ tr.side i) :
    relationAt (s.auxiliary l p).corr d w v f i = relationAt (s.wordP l r) d w v f i := by
  funext N
  exact congrArg List.sum (List.map_congr_left fun u _ =>
    s.corr_periodic l p r _ _ h (inside_insertion z u))

end Seed
end ExactContacts
