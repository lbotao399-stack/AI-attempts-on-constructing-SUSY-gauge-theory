import XuGap.PartnerOrientation

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# Antilinear transport of complete bra expressions

This inductive graph covers the vacuum, all products of source rows,
and arbitrary complex linear combinations. The contraction rule follows
from the right CAR and preservation of the bilinear pairing under a
simultaneous partner change and scalar conjugation.
-/

variable {n : ℕ}

inductive Mates : Bra (Slot n) → Bra (Slot n) → Prop where
  | unit : Mates 1 1
  | add {a b a' b'} : Mates a b → Mates a' b' → Mates (a+a') (b+b')
  | smul (c : ℂ) {a b} : Mates a b → Mates (c • a) (conj c • b)
  | append (u : Test (Slot n)) {a b} : Mates a b → Mates (raw u a) (raw (partner u) b)

variable {a b : Bra (Slot n)}

theorem Mates.zero : Mates (0 : Bra (Slot n)) 0 := by
  simpa only [map_zero,zero_smul] using Mates.smul 0 (Mates.unit (n := n))

theorem Mates.neg (h : Mates a b) : Mates (-a) (-b) := by
  simpa only [map_neg,map_one,neg_one_smul] using h.smul (-1)

theorem Mates.sub {c d : Bra (Slot n)} (h : Mates a b) (k : Mates c d) :
    Mates (a-c) (b-d) := by
  rw [sub_eq_add_neg,sub_eq_add_neg]
  exact h.add k.neg

theorem Mates.contract (h : Mates a b) (z : Test (Slot n)) :
    Mates (remove z a) (remove (partner z) b) := by
  induction h with
  | unit =>
    rw [remove_empty,remove_empty]
    exact Mates.zero
  | add _ _ h k =>
    rw [map_add,map_add]
    exact h.add k
  | smul c _ h =>
    rw [map_smul,map_smul]
    exact h.smul c
  | append u h k =>
    rw [remove_raw,remove_raw,partner_dot]
    exact (h.smul _).sub (k.append u)

theorem Mates.center (h : Mates a b) (u : Test (Slot n)) :
    Mates (centered charge u a) (centered charge (partner u) b) := by
  rw [centered_apply,centered_apply,← partner_move charge_fixed]
  exact (h.append u).add (h.contract _)

theorem Mates.other (h : Mates a b) (u : Test (Slot n)) :
    Mates (centered charge (partner u) a) (-centered charge u b) := by
  have t := h.center (partner u)
  rwa [partner_twice,map_neg,LinearMap.neg_apply] at t

#print axioms XuGap.OriginalMeasure.Occupied.Mates.zero
#print axioms XuGap.OriginalMeasure.Occupied.Mates.neg
#print axioms XuGap.OriginalMeasure.Occupied.Mates.sub
#print axioms XuGap.OriginalMeasure.Occupied.Mates.contract
#print axioms XuGap.OriginalMeasure.Occupied.Mates.center
#print axioms XuGap.OriginalMeasure.Occupied.Mates.other

end XuGap.OriginalMeasure.Occupied
