import XuGap.WardGramIdentity
import XuGap.ExteriorEquation

/-!
# A test functional for any finite skew matrix

This auxiliary functional will only be used to identify the scalar
matching polynomial. The physical reading stays on the original links.
-/

noncomputable section
open scoped Matrix BigOperators
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
namespace XuGap.WardContact

variable {N : ℕ} [NeZero N] (A : Kernel N)

def evaluate : Ket (Fin N) :=
  ExteriorAlgebra.liftAlternating (alternatingWord A)

theorem evaluate_blade {k : ℕ} (f : Rows N k) :
    evaluate A (blade f) = orderedWord N k A f := by
  rw [evaluate,blade,ExteriorAlgebra.liftAlternating_apply_ιMulti]
  rfl

theorem evaluate_vacuum : evaluate A 1 = pfaffianOrdered N A := by
  let f : Rows N 0 := fun i => i.elim0
  rw [← blade_nil f,evaluate_blade]
  rfl

theorem evaluate_contract (e : Even N) (s : Skew A) (z : Row N) (x : Bra (Fin N)) :
    evaluate A (raw (z ᵥ* A) x) = evaluate A (remove z x) := by
  suffices (evaluate A).comp (raw (z ᵥ* A)) =
      (evaluate A).comp (remove z) from DFunLike.congr_fun this x
  apply blade_ext
  intro k f
  simp only [LinearMap.comp_apply]
  cases k with
  | zero =>
    rw [blade_nil,remove_empty,map_zero]
    rw [← blade_nil f,raw_apply,← blade_snoc,evaluate_blade]
    apply word_empty_degree
    rw [Nat.even_iff] at e
    omega
  | succ k =>
    obtain ⟨g,u,rfl⟩ : ∃ (g : Rows N k) (u : Row N), f = Fin.snoc g u :=
      ⟨Fin.init f, f (Fin.last k), (Fin.snoc_init_self f).symm⟩
    rw [exterior_contact,raw_apply,blade_snoc,← blade_append,map_sub,map_sum]
    simp only [map_smul,evaluate_blade,smul_eq_mul]
    exact contact_all A g s u z

#print axioms XuGap.WardContact.evaluate
#print axioms XuGap.WardContact.evaluate_blade
#print axioms XuGap.WardContact.evaluate_vacuum
#print axioms XuGap.WardContact.evaluate_contract

end XuGap.WardContact
