import ReadingFit.Slot

/-! The primal action on coloured spinor polynomials. Its transpose is the projected test on arrays. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
namespace ReadingFit

abbrev PolynomialTest := Atom →₀ ℂ

def basisAtom (p : Atom) : PolynomialTest := Finsupp.single p 1

def summand (P : Symbol) (p : Atom) (b : Multi) : PolynomialTest :=
  ∑ i : Spin, (monomial p.1 b * block P b i p.2.1) • basisAtom (lowerIndex p b i)

def project (P : Symbol) : Module.End ℂ PolynomialTest :=
  Finsupp.linearCombination ℂ fun p => ∑ b ∈ Finset.Iic p.1, summand P p b

theorem AtOrigin.base {P : Symbol} (h : AtOrigin P) (p : Atom) :
    summand P p 0 = basisAtom p := by
  simp [summand,h.diagonal,monomial_zero,lowerIndex,ite_smul]

theorem AtOrigin.split {P : Symbol} (h : AtOrigin P) (p : Atom) :
    project P (basisAtom p) =
      basisAtom p + ∑ b ∈ (Finset.Iic p.1).erase 0, summand P p b := by
  unfold project
  rw [show basisAtom p = Finsupp.single p (1:ℂ) from rfl,
    Finsupp.linearCombination_single,one_smul,← Finset.add_sum_erase _ _
      (Finset.mem_Iic.mpr (show (0:Multi) ≤ p.1 from fun _ => Nat.zero_le _)),h.base]
  rfl

theorem dual_pair (P : Symbol) (x : Atom → ℂ) (p : Atom) :
    Finsupp.linearCombination ℂ x (project P (basisAtom p)) = slot P x p := by
  simp only [project,basisAtom,summand,evaluate,term,Finsupp.linearCombination_single,
    one_smul,map_sum,map_smul,smul_eq_mul,one_mul]

end ReadingFit

#print axioms ReadingFit.AtOrigin.base
#print axioms ReadingFit.AtOrigin.split
#print axioms ReadingFit.dual_pair
