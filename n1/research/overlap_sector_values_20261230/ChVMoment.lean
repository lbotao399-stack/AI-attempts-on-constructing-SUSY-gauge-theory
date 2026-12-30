import ChVPoints
import VaEnd

/-!
# The moment is order independent and ignores all odd insertions
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
namespace ChiralValues
variable {T : Theory}

open SectorValue

variable {E : T.H → T.U.smooth}
    {z : T.L →ₗ[ℂ] (T.H →L[ℂ] T.H)} {n : ℕ}

theorem pair (s : Seed T) (g : Graded T) (p : Projection T E)
    (q : Values T E z) (V W : T.L) : Commute (z V) (z W) := by
  have h := corner_value s g p q V
  have k := corner_value s g p q W
  obtain ⟨_,⟨u,_⟩,_⟩ := isometry s _ h
  obtain ⟨_,⟨v,_⟩,_⟩ := isometry s _ k
  exact VacuumCorner.commute s g h k u v

theorem pairwise (s : Seed T) (g : Graded T) (p : Projection T E)
    (q : Values T E z) (l : List (T.H →L[ℂ] T.H)) (k : ∀ A ∈ l, ∃ V, z V = A) :
    List.Pairwise Commute l := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a l ih =>
    refine List.pairwise_cons.mpr ⟨?_,ih (fun u h => k _ (List.mem_cons_of_mem _ h))⟩
    intro b hb
    obtain ⟨V,rfl⟩ := k a (List.mem_cons_self ..)
    obtain ⟨W,rfl⟩ := k b (List.mem_cons_of_mem _ hb)
    exact pair s g p q V W

theorem reorder (s : Seed T) (g : Graded T) (p : Projection T E)
    (q : Values T E z) (V : Fin n → T.L) (σ : Equiv.Perm (Fin n)) :
    moment T z (V ∘ σ) = moment T z V := by
  refine (σ.ofFn_comp_perm fun i => z (V i)).prod_eq' (pairwise s g p q _ ?_)
  intro A e
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp e
  exact ⟨V (σ i),rfl⟩

theorem even_value (s : Seed T) (g : Graded T) (p : Projection T E)
    (q : Values T E z) (V : T.L) : z (piece T false V) = z V := by
  have h := congrArg z (parts T V)
  rw [map_add,odd_value s g p q _ (odd_part T V),add_zero] at h
  exact h

theorem grade_moment (s : Seed T) (g : Graded T) (p : Projection T E)
    (q : Values T E z) (V : Fin n → T.L) (a : Fin n → Bool) (k : a ≠ fun _ => false) :
    moment T z (fun i => piece T (a i) (V i)) = 0 := by
  obtain ⟨i,h⟩ := Function.ne_iff.mp k
  have j : a i = true := Bool.eq_true_of_not_eq_false h
  apply List.prod_eq_zero
  refine List.mem_ofFn.mpr ⟨i,?_⟩
  simp only [j]
  exact odd_value s g p q _ (odd_part T _)

#print axioms ChiralValues.pair
#print axioms ChiralValues.pairwise
#print axioms ChiralValues.reorder
#print axioms ChiralValues.even_value
#print axioms ChiralValues.grade_moment
end ChiralValues
