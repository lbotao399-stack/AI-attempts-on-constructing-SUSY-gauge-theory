import ReadingFit.Pair

/-! The example uses the colour contraction. The missing test is a pair of constants, with no uncontracted colour index. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
namespace ReadingFit

def paint (a : Fin 3) (x : Atom → ℂ) (p : Atom) :=
  if p.2.2 = a then x (p.1,p.2.1,0) else 0

theorem paint_slot (P : Symbol) (a : Fin 3) (x : Atom → ℂ) :
    slot P (paint a x) = paint a (slot P x) := by
  funext p
  by_cases e : p.2.2 = a <;> simp [paint,evaluate,term,lowerIndex,e]

variable (K : Kernel) (M : ℕ) [NeZero M]

theorem seed_colour (j : Spin) (a : Fin 3) :
    seed K M j a = paint a (seed K M j 0) := by
  apply (physical_origin K M).tri.inj
  rw [seed_read,paint_slot,seed_read]
  funext p
  by_cases e : p.2.2 = a <;> simp [Prod.ext_iff,delta,paint,e]

def pairSeeds : ArrayRow := ∑ a : Fin 3, alternating (seed K M 0 a) (seed K M 1 a)

theorem colour_trace (p q : Atom) :
    pairSeeds K M [p,q] = if p.2.2=q.2.2 then
      alternating (seed K M 0 0) (seed K M 1 0) [(p.1,p.2.1,0),(q.1,q.2.1,0)] else 0 := by
  unfold pairSeeds
  rw [Finset.sum_apply,Finset.sum_eq_single p.2.2]
  · rw [seed_colour K M 0 p.2.2,seed_colour K M 1 p.2.2]
    by_cases e : q.2.2 = p.2.2
    · simp [alternating,paint,e]
    · simp [alternating,paint,e,Ne.symm e]
  · intro a _ ne
    rw [seed_colour K M 0 a,seed_colour K M 1 a]
    simp [alternating,paint,Ne.symm ne]
  · simp

end ReadingFit

#print axioms ReadingFit.paint_slot
#print axioms ReadingFit.seed_colour
#print axioms ReadingFit.colour_trace
