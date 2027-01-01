import ReadingFit.Monomial

/-! Recover arbitrary finite Taylor polynomials without increasing the allowed degree. One lifting argument works in every colour. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
namespace ReadingFit

def through (d : ℕ) := Submodule.span ℂ (basisAtom '' {p | degree p ≤ d})

theorem in_through {p : Atom} {d : ℕ} (h : degree p ≤ d) : basisAtom p ∈ through d :=
  Submodule.subset_span ⟨p,h,rfl⟩

theorem tails {p : Atom} (P : Symbol) (T : Submodule ℂ PolynomialTest)
    (e : ∀ q, degree q < degree p → basisAtom q ∈ T) :
    (∑ b ∈ (Finset.Iic p.1).erase 0, summand P p b) ∈ T := by
  refine T.sum_mem fun b h => ?_
  obtain ⟨ne,le⟩ := Finset.mem_erase.mp h
  exact T.sum_mem fun i _ => T.smul_mem _ (e _ (order_lt (Finset.mem_Iic.mp le) ne i))

theorem AtOrigin.forward {P : Symbol} (h : AtOrigin P) (d : ℕ) :
    (through d).map (project P) ≤ through d := by
  rw [through,Submodule.map_span]
  apply Submodule.span_le.mpr
  rintro _ ⟨_,⟨p,hp,rfl⟩,rfl⟩
  rw [h.split]
  exact (through d).add_mem (in_through hp)
    (tails P _ fun _ v => in_through (le_trans v.le hp))

theorem AtOrigin.lift_atom {P : Symbol} (h : AtOrigin P) (d : ℕ) (p : Atom) (hp : degree p ≤ d) :
    basisAtom p ∈ (through d).map (project P) := by
  induction p using (measure degree).wf.induction with
  | h p ih =>
    have a : project P (basisAtom p) ∈ (through d).map (project P) :=
      ⟨_,in_through hp,rfl⟩
    rw [h.split] at a
    exact (Submodule.add_mem_iff_left _
      (tails P _ fun q v => ih q v (v.le.trans hp))).mp a

theorem AtOrigin.onto {P : Symbol} (h : AtOrigin P) (d : ℕ) :
    (through d).map (project P) = through d := by
  refine le_antisymm (h.forward _) (Submodule.span_le.mpr ?_)
  rintro _ ⟨p,hp,rfl⟩
  exact h.lift_atom d p hp

end ReadingFit

#print axioms ReadingFit.in_through
#print axioms ReadingFit.tails
#print axioms ReadingFit.AtOrigin.forward
#print axioms ReadingFit.AtOrigin.lift_atom
#print axioms ReadingFit.AtOrigin.onto
