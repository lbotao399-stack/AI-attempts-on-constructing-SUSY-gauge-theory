import OrderedIndex.Room

/-! A large kernel kills the numerator itself. No vacuum density comparison enters. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators Matrix ComplexConjugate
open LatticeGap LatticeDag LatticeDag.Ordered
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open XuGap.Sprint01
open LatticeCharacter
open LatticeDag.Compact MeasureTheory
namespace OrderedIndex

variable (r : ActualU1FiniteRegulator) (U : r.gaugeConfig)
    (h : gaugeDensity r.beta U ≠ 0)
include h

theorem too_short (l : List r.slots) (lt : l.length < modeCount r U) :
    berezin U 0 (orderWord l) = 0 := by
  have b := below_centered r U h l.length lt (unitRow ∘ l.get)
  rw [centered_phase, LinearMap.comp_apply, tilt_blade, map_smul, smul_eq_mul] at b
  rw [ordered_read, letters_slots]
  exact (mul_eq_zero.mp b).resolve_left (pow_ne_zero _ (neg_ne_zero.mpr Complex.I_ne_zero))

theorem above_ceiling {d : ℕ} {P : Obs r.geometry.n}
    (hd : P ∈ room r.geometry.n d) (lt : d < 3 * modeCount r U) :
    berezin U 0 (order P) = 0 := by
  induction hd using Submodule.span_induction with
  | mem _ hP =>
    obtain ⟨l,a,rfl⟩ := hP
    rw [PairedWords.order_mon]
    exact too_short r U h l (by omega)
  | zero => rw [map_zero, map_zero]
  | add _ _ _ _ a b => rw [map_add, map_add, a, b, add_zero]
  | smul c _ _ a => rw [map_smul, map_smul, a, smul_zero]

theorem within_ceiling {d : ℕ} {P : Obs r.geometry.n} (hd : P ∈ room r.geometry.n d)
    (hne : berezin U 0 (order P) ≠ 0) :
    3 * modeCount r U ≤ d ∧ |indexValue r U| ≤ (modeCount r U : ℤ) :=
  ⟨le_of_not_gt (fun g => hne (above_ceiling r U h hd g)), index_bound r U h⟩

end OrderedIndex

#print axioms OrderedIndex.too_short
#print axioms OrderedIndex.above_ceiling
#print axioms OrderedIndex.within_ceiling
