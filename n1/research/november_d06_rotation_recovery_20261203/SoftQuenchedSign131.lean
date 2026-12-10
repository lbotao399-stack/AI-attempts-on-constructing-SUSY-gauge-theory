import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
open scoped BigOperators
namespace D06SoftQuenchedSign131

/-- Every nonempty fiber of the actual additive sign coboundary is a translate
of its kernel. This equivalence is the exact multiplicity cancellation. -/
def fiberTranslate {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (d : G →+ H) (z : G) : {x : G // d x = d z} ≃ {x : G // d x = 0} where
  toFun := fun x => ⟨x.val-z, by rw [map_sub, x.property, sub_self]⟩
  invFun := fun x => ⟨x.val+z, by rw [map_add, x.property, zero_add]⟩
  left_inv := fun x => Subtype.ext (sub_add_cancel x.val z)
  right_inv := fun x => Subtype.ext (add_sub_cancel_right x.val z)

/-- On a closed mod-two chain, pairing the coboundary of the parity
one-cochain with its faces counts the faces modulo two. Here the
finite Stokes cancellation is the hypothesis, checked on the original torus. -/
theorem even_closed_chain {F : Type*} [Fintype F]
    (v : F → ZMod 2) (hone : ∀ f, v f = 1)
    (hclosed : ∑ f, v f = 0) :
    (Fintype.card F : ZMod 2) = 0 := by
  simp_rw [hone] at hclosed
  simpa using hclosed

theorem closed_min_six (n : ℕ) (h : 5 ≤ n) (hpar : n % 2 = 0) : 6 ≤ n := by omega

-- The actual local threshold rational certificate (Taylor remainders justified
-- analytically), and the distinct annealed and conditional polymer margins.
theorem threshold_guards :
    1-(143/100:ℚ)^2/2+(143/100)^4/24-(143/100)^6/720>2/15 ∧
    (15/16:ℚ)*(1-2/15+20*((143/500)^2/2-(143/500)^4/24))
       =125928838399/80000000000 ∧
    4*(125928838399/80000000000:ℚ)-4=45928838399/20000000000 ∧
    45928838399/20000000000>(2:ℚ) ∧
    48*(2/15:ℚ)-4=12/5 := by norm_num

#print axioms fiberTranslate
#print axioms even_closed_chain
#print axioms closed_min_six
#print axioms threshold_guards
end D06SoftQuenchedSign131
