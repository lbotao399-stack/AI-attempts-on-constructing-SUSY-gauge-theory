import OrderedIndex.Contact

/-! The undivided ordered coefficient has exactly the signed overlap index, with the external phase kept. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators Matrix ComplexConjugate
open LatticeGap LatticeDag LatticeDag.Ordered
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open XuGap.Sprint01
namespace OrderedIndex

variable {n : ℕ} [NeZero n]

theorem fock_phase (e : Even n) (U : Config n) (l : List (Slot n)) :
    fockForm (reference n) (Sprint01.word l (original U)) =
      (-Complex.I) ^ l.length * berezin U 0 (orderWord l) := by
  rw [Sprint01.word, ← List.ofFn_get l, List.map_ofFn, List.ofFn_get,
      ← phi_coefficient, phi_unitary e, chart_original, centered_phase, LinearMap.comp_apply,
      tilt_blade, map_smul, smul_eq_mul, ordered_read, letters_slots]

theorem occupied (e : Even n) (U : Config n) (l : List (Slot n)) :
    berezin U 0 (orderWord l) = Complex.I ^ l.length *
      fockForm (reference n) (Sprint01.word l (original U)) := by
  rw [fock_phase e, ← mul_assoc, ← mul_pow, mul_neg, Complex.I_mul_I, neg_neg, one_pow, one_mul]

theorem selection (r : ActualU1FiniteRegulator) (U : r.gaugeConfig)
    (h : gaugeDensity r.beta U ≠ 0) (l : List r.slots)
    (hw : berezin U 0 (orderWord l) ≠ 0) : degree l = indexValue r U := by
  apply degreeExact r U h l
  rw [fock_phase r.geometry.even]
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr Complex.I_ne_zero)) hw

end OrderedIndex

#print axioms OrderedIndex.fock_phase
#print axioms OrderedIndex.occupied
#print axioms OrderedIndex.selection
