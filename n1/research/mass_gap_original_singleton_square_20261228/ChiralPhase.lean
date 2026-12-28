import XuGap.LabelSplits

/-!
# Phases of a diagonal assignment

There is an integer charge per complete pair. The final equality
of charges uses the original centered Ward identity on the given
gauge field, before gauge averaging.
-/

noncomputable section
open Matrix
open scoped ComplexConjugate
namespace XuGap
open ActualFiniteSU2OverlapU01

variable {n : ℕ}

def labelCharge (l : List (PairLabel n)) : ℤ := (l.map PairLabel.sign).sum

theorem pair_phase_one (x : PairLabel n) :
    -Complex.I = Complex.I ^ x.sign * -(x.sign:ℂ) ∧
    Complex.I = Complex.I ^ (-x.sign) * -(x.sign:ℂ) := by
  rcases x.unit with h | h <;> simp [h,Complex.inv_I]

theorem pair_phase (l : List (PairLabel n)) :
    (-Complex.I)^l.length = Complex.I ^ labelCharge l * pairCoeff l ∧
    Complex.I^l.length = Complex.I ^ (-labelCharge l) * pairCoeff l := by
  induction l with
  | nil => simp [pairCoeff,labelCharge]
  | cons x l ih =>
    have he : labelCharge (x::l) = x.sign + labelCharge l := rfl
    have h := pair_phase_one x
    constructor
    · rw [List.length_cons,pow_succ,ih.1,h.1,he,zpow_add₀ Complex.I_ne_zero,pairCoeff]
      ring
    rw [List.length_cons,pow_succ,ih.2,he,neg_add,zpow_add₀ Complex.I_ne_zero,pairCoeff]
    calc
      _ = (Complex.I ^ (-labelCharge l) * pairCoeff l) * (Complex.I ^ (-x.sign) * -(x.sign:ℂ)) :=
        congrArg (_ * ·) h.2
      _ = _ := by ring

variable [NeZero n]

theorem pairRows_chirality (l : List (PairLabel n)) :
    ∃ z, chiralRows (pairRows l).rows z ∧
      (∑ j, z j) = 2 * (labelCharge l : ℂ) := by
  induction l with
  | nil =>
    refine ⟨0,fun i => Fin.elim0 i,?_⟩
    simp [labelCharge]
  | cons x l ih =>
    obtain ⟨z,hz,he⟩ := ih
    refine ⟨Fin.append z ![(x.sign:ℂ),(x.sign:ℂ)],?_,?_⟩
    · intro i
      refine Fin.addCases (m := (pairRows l).size) (n := 2) ?_ ?_ i
      · intro j
        simp only [pairRows,TestWord.attach,appendedRows,Fin.append_left]
        exact hz j
      intro j
      simp only [pairRows,TestWord.attach,appendedRows,Fin.append_right]
      fin_cases j
      · exact x.chiral.2
      exact x.chiral.partner.2
    have h : labelCharge (x::l) = x.sign + labelCharge l := rfl
    change (∑ j : Fin ((pairRows l).size + 2), Fin.append z ![(x.sign:ℂ),(x.sign:ℂ)] j) = _
    rw [Fin.sum_univ_add,Fin.sum_univ_two,h]
    simp only [Fin.append_left,Fin.append_right,he,Int.cast_add]
    simp
    ring

end XuGap

#print axioms XuGap.pair_phase_one
#print axioms XuGap.pair_phase
#print axioms XuGap.pairRows_chirality
