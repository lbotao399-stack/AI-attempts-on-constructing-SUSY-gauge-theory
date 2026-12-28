import XuGap.DiagonalPairs

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# A short-distance obstruction to opposite signs

Duplicating the common list in the convolution gives the same
sign test in every restriction. If two coefficients of opposite
sign differ on a minimal number of occurrences, each nontrivial
intermediate coefficient must vanish.
-/

variable {J : Type} {P : List J → ℝ}

theorem impossible_triple {a b c : ℝ} (ha : 0 ≤ a*c) (hb : 0 ≤ b*c)
    (h : a*b < 0) (hc : c ≠ 0) : False := by
  have e := mul_nonneg ha hb
  rw [mul_mul_mul_comm] at e
  exact (not_lt_of_ge e) (mul_neg_of_neg_of_pos h (mul_self_pos.mpr hc))

def Closer (P : List J → ℝ) (n : ℕ) : Prop :=
  ∀ a b s, a.length + b.length < n → 0 ≤ P (a++s) * P (b++s)

variable (h : PairRules P)
include h

theorem PairRules.exchange (a b s : List J) :
    P (a++(b++s)) = P (b++(a++s)) := by
  rw [← List.append_assoc,← List.append_assoc]
  exact h.perm (List.perm_append_comm.append_right _)

theorem PairRules.blocked (a b c d s : List J)
    (hn : P (a++b++s) * P (c++d++s) < 0)
    (ih : Closer P (a.length + b.length + c.length + d.length)) :
    P (a++c++s) * P (b++d++s) ≤ 0 := by
  by_cases t : b.length + c.length = 0
  · have hb : b = [] := List.length_eq_zero_iff.mp (by omega)
    have hc : c = [] := List.length_eq_zero_iff.mp (by omega)
    simpa only [hb,hc,List.nil_append,List.append_nil] using hn.le
  by_cases u : a.length + d.length = 0
  · have ha : a = [] := List.length_eq_zero_iff.mp (by omega)
    have hd : d = [] := List.length_eq_zero_iff.mp (by omega)
    rw [mul_comm]
    simpa only [ha,hd,List.nil_append,List.append_nil] using hn.le
  by_contra! hp
  have e := ih b c (a++s) (by omega)
  have f := ih d a (c++s) (by omega)
  rw [h.exchange b a,h.exchange c a,← List.append_assoc,← List.append_assoc] at e
  rw [h.exchange d c,← List.append_assoc,← List.append_assoc] at f
  exact impossible_triple e f hn (left_ne_zero_of_mul hp.ne')

#print axioms XuGap.OriginalMeasure.Occupied.impossible_triple
#print axioms XuGap.OriginalMeasure.Occupied.PairRules.exchange
#print axioms XuGap.OriginalMeasure.Occupied.PairRules.blocked

end XuGap.OriginalMeasure.Occupied
