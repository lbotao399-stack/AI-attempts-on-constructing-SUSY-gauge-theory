import SectorGap.JetBest

/-!
# Optimality at each weight

All competitors must agree as classical polynomials. The distance is
computed on the list of raw coefficients. The Pythagorean identity
keeps the slack when a competitor is changed.
-/

noncomputable section
open LatticeGap LatticeDag.Symmetry
open SectorGap.LocalOrder.Wick (roster)
namespace SectorGap.LocalOrder.Jets

def sizeSq (k : ℕ) (P : Raw) : ℝ := ∑ l ∈ roster k, Complex.normSq (coeffL l P)

theorem size_positive {k : ℕ} {Y : Raw} (d : Y ∈ slice k) (e : Y ≠ 0) : 0 < sizeSq k Y := by
  have a : 0 ≤ sizeSq k Y := Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  apply lt_of_le_of_ne a
  intro h
  have b := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Complex.normSq_nonneg _)).mp
    (show (∑ l ∈ roster k, Complex.normSq (coeffL l Y)) = 0 from h.symm)
  apply e
  rw [slice_sum d]
  exact Finset.sum_eq_zero fun i hi => by rw [Complex.normSq_eq_zero.mp (b i hi),zero_smul]

theorem size_add (k : ℕ) (X : Raw) {Y : Raw} (d : Y ∈ slice k) :
    sizeSq k (X+Y) = sizeSq k X + sizeSq k Y + 2 * (pairing X Y).re := by
  have e := congrArg (pairing X) (slice_sum d)
  simp only [map_sum,map_smul,smul_eq_mul,pair_word] at e
  rw [e,Complex.re_sum,Finset.mul_sum]
  unfold sizeSq
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_add,add_comm (coeffL i X),Complex.normSq_add,add_comm (Complex.normSq (coeffL i Y))]
  rfl

theorem pythagoras {k : ℕ} {P Q : Raw} (b : P ∈ level k)
    (h : Q ∈ slice k) (e : classicalZero.mkQ Q = classicalZero.mkQ P) :
    sizeSq k (P-Q) = sizeSq k (P-best P) + sizeSq k (best P-Q) := by
  have a := best_level b
  have d : best P - Q ∈ nulls k :=
    ⟨sub_mem a.inside h,(Submodule.Quotient.eq classicalZero).mp ((best_class P).trans e.symm)⟩
  have s := size_add k (P-best P) d.1
  rw [a.perp _ d,Complex.zero_re,mul_zero,add_zero,sub_add_sub_cancel] at s
  exact s

theorem strictly_best {k : ℕ} {P Q : Raw} (b : P ∈ level k)
    (h : Q ∈ slice k) (e : classicalZero.mkQ Q = classicalZero.mkQ P) (z : Q ≠ best P) :
    sizeSq k (P-best P) < sizeSq k (P-Q) := by
  rw [pythagoras b h e]
  exact lt_add_of_pos_right _ (size_positive (sub_mem (best_level b).inside h)
    (sub_ne_zero.mpr z.symm))

end SectorGap.LocalOrder.Jets

#print axioms SectorGap.LocalOrder.Jets.size_positive
#print axioms SectorGap.LocalOrder.Jets.pythagoras
#print axioms SectorGap.LocalOrder.Jets.strictly_best
