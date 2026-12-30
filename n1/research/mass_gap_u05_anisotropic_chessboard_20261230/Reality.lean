import StripBound.Labels

/-! The adjoint squares to one only modulo null labels. Reflection gives a Hermitian pairing. -/
noncomputable section
namespace StripBound
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap LatticeDag LatticeDag.BoundsSplit
open scoped ComplexConjugate
open LatticeDag.FieldNodes
variable {o : Ops} {G : Points} {S : Schwinger}
variable {u v w z : Word} {p q : Mark} {f g : Test} {U V W : Label}
variable {a b t s δ ℓ ε : ℝ} {x y : E4} {j k m n : ℕ}
variable {θ : Fin 4 → Label → Label}
open MeasureTheory Function
def twice (o : Ops) (p : Mark) : Mark := (o.star (o.star p.1),p.2)

theorem bra_bra (o : Ops) (u : Word) : bra o (bra o u) = u.map (twice o) := by
  rw [bra,bra,reflW,reflW,List.map_reverse,List.reverse_reverse,List.map_map]
  apply List.map_congr_left
  intro p _
  exact Prod.ext rfl (reflT_reflT _ _)

theorem twice_val (c : PointClauses S G o) (r : ReflectionClauses S G o)
    (v : Word) (h : Ordered (u ++ v ++ w)) :
    val S (u ++ v.map (twice o) ++ w) = val S (u ++ v ++ w) := by
  induction v generalizing u with
  | nil => rfl
  | cons p v ih =>
    rw [List.append_assoc,List.cons_append] at h
    have a := relabel h (o.star (o.star p.1))
    have z := slot_null c a (r.star_star p.1)
    have t := ih (u := u ++ [twice o p]) (by simpa only [List.append_assoc,
      List.singleton_append,twice] using a)
    simpa only [List.map_cons,List.append_assoc,List.cons_append,List.singleton_append,
      twice] using t.trans (by simpa only [List.append_assoc,List.singleton_append,twice] using z :
        val S (u ++ [twice o p] ++ v ++ w) = val S (u ++ p :: v ++ w))

def pairing (S : Schwinger) (o : Ops) (u v : Word) := val S (bra o u ++ v)

theorem conjugate_pairing (c : PointClauses S G o) (r : ReflectionClauses S G o)
    (hu : Positive u) (hv : Positive v) :
    pairing S o v u = conj (pairing S o u v) := by
  have e := r.real _ _ (bridge_order hu hv o) ((reflected_word o _ _).2 rfl)
  rw [bra_join,bra_bra] at e
  have z := twice_val c r u (w := []) (u := bra o v)
    (by rw [List.append_nil];exact bridge_order hv hu o)
  rw [List.append_nil,List.append_nil] at z
  exact z.symm.trans e

theorem pair_move (c : PointClauses S G o) (q : TranslationClause G)
    (hu : Positive u) (hv : Positive v) (h : 0 ≤ t) :
    pairing S o (slide 0 t u) v = pairing S o u (slide 0 t v) := by
  have a := common_shift c q (bridge_order (slide_positive hu h) hv o) (axis 0 t)
  change val S (slide 0 t (bra o (slide 0 t u) ++ v)) = _ at a
  rw [slide_append,bra_time,slide_twice,add_neg_cancel,slide_zero] at a
  rw [pairing,bra_time,pairing]
  exact a.symm

#print axioms StripBound.twice
#print axioms StripBound.bra_bra
#print axioms StripBound.twice_val
#print axioms StripBound.pairing
#print axioms StripBound.conjugate_pairing
#print axioms StripBound.pair_move

end StripBound
end
