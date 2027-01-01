import ColumnTwist.Normal
import ColumnTwist.SumLaw

/-! The starts add their covariances when the first operation retains every scalar the second may need. This is an identity on ordered raw polynomials. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix ContDiff
open LatticeGap LatticeDag LatticeDag.Symmetry
open LatticeCharacter
namespace ColumnTwist

variable {C D : Factor → Factor → ℂ}

theorem starts_word (h : Parity C) (d : Parity D) (l : List Factor) (a b : Bool)
    (e : a = true → b = true) :
    start C a (start D b (word l)) = start (C+D) a (word l) := by
  induction l using by_partners generalizing a b with
  | z => cases a <;> cases b <;> simp_all [word_nil,start_unit]
  | s p l ih ih' =>
    have k := pass_cut d ((start C a).comp (start D b))
      (start (C+D) a) p l (fun j => ih' j a b e)
    simp only [LinearMap.comp_apply] at k
    rw [word_cons,insert_word p d,map_sub,insert_linear p h,ih true true id,
      derivative_start h d p l,k,insert_word p (parity_sum h d),partial_add h d,map_add]
    have r := pass_cut h ((start C a).comp (start D true))
      (start (C+D) a) p l (fun j => ih' j a true (fun _ => rfl))
    simp only [LinearMap.comp_apply] at r
    rw [r,sub_sub]

end ColumnTwist

#print axioms ColumnTwist.starts_word
