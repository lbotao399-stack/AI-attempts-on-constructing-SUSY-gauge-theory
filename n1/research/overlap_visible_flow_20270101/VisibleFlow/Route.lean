import VisibleFlow.StepsAt
import LevelFlow.Reference

/-! All position sets and both directions of the transport use the same replacement route. The product is taken in its original order. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open ReadingFit
namespace VisibleFlow

variable {V : ℕ → Type} [∀ n, AddCommGroup (V n)] [∀ n, Module ℂ (V n)]
variable {d : ℕ} {ι : Type} [Fintype ι]
    {Q : ∀ n, Module.End ℂ (V n)}

open LevelFlow

def Admissible (R : List (Layer V d)) (Q : ∀ n, Module.End ℂ (V n)) : Prop :=
  ∀ S ∈ R, visible S Q

def Equivalent (R W : List (Layer V d)) :=
  R.length = W.length ∧ stretch R = stretch W ∧
    ∀ (κ : Type) [Fintype κ], path κ R = path κ W

variable {R W : List (Layer V d)}

theorem admit_old (h : Aligned R Q) : Admissible R Q :=
  fun S e => old S (h S e)

theorem route (h : Admissible R Q) : ∃ W, Aligned W Q ∧ Equivalent R W := by
  induction R with
  | nil => exact ⟨[],fun _ e => False.elim (List.not_mem_nil e),rfl,rfl,fun _ _ => rfl⟩
  | cons S R ih =>
    have t := h S List.mem_cons_self
    obtain ⟨U,g,u,s,e⟩ := ih (fun M k => h M (List.mem_cons_of_mem S k))
    refine ⟨revision S t :: U,g.adjoin (aligned _ t),by simp [u],?_,?_⟩
    · change S.spacing * stretch R = S.spacing * stretch U
      rw [s]
    · intro κ f
      apply LinearEquiv.ext
      intro x
      rw [path_cons,path_cons,unchanged_matrix,e]

theorem Equivalent.up (e : Equivalent R W) (κ : Type) [Fintype κ] :
    flowing R κ = flowing W κ := by
  rw [flowing,flowing,e.2.1,e.2.2 κ]

theorem Equivalent.inverse (e : Equivalent R W) (κ : Type) [Fintype κ] :
    returnTo R κ = returnTo W κ := by
  rw [returnTo,returnTo,e.2.1,e.2.2 κ]

theorem Equivalent.ref (e : Equivalent R W) (a : ℂ) (κ : Type) [Fintype κ] :
    atReference R a κ = atReference W a κ := by
  rw [atReference,atReference,e.inverse]

theorem at_start (h : Admissible R Q) (a : ℂ) (x : Rows V ι d) :
    atReference R a ι (action Q ι d x) = action Q ι d (atReference R a ι x) := by
  obtain ⟨W,k,e⟩ := route h
  rw [e.ref,k.reference]

end VisibleFlow

#print axioms VisibleFlow.admit_old
#print axioms VisibleFlow.route
#print axioms VisibleFlow.Equivalent.up
#print axioms VisibleFlow.Equivalent.inverse
#print axioms VisibleFlow.Equivalent.ref
#print axioms VisibleFlow.at_start
