import OrderedIndex.Band
import OrderedIndex.First

/-! Sharpness at a fixed configuration for slot probes. This argument neither constructs a renormalized observable nor asserts any integrated lower bound. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators Matrix ComplexConjugate
open LatticeGap LatticeDag LatticeDag.Ordered
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open XuGap.Sprint01
namespace OrderedIndex

theorem probe_cost {n k : ℕ} [NeZero n] (f : Fin k → Test (Slot n)) :
    probe f ∈ room n (3 * k) := by
  induction k with
  | zero => rw [probe, List.ofFn_zero, List.prod_nil]; exact room_one _
  | succ k ih =>
    rw [probe, List.ofFn_succ, List.prod_cons, Nat.mul_succ, Nat.add_comm]
    exact room_mul (room_row _) (ih (fun j => f j.succ))

variable (r : ActualU1FiniteRegulator) (U : r.gaugeConfig)
    (ha : gaugeDensity r.beta U ≠ 0)
include ha

theorem first_slot :
    ∃ l : List r.slots, l.length = modeCount r U ∧ degree l = indexValue r U ∧
      berezin U 0 (orderWord l) ≠ 0 := by
  obtain ⟨f,hf⟩ := first_probe r U ha
  by_contra hn
  apply hf
  suffices h : ∀ P ∈ room r.geometry.n (3 * modeCount r U), berezin U 0 (order P) = 0 from
    h _ (probe_cost f)
  intro P hP
  induction hP using Submodule.span_induction with
  | mem _ hm =>
    obtain ⟨l,b,rfl⟩ := hm
    rw [PairedWords.order_mon]
    by_cases hl : l.length < modeCount r U
    · exact too_short r U ha l hl
    by_contra ne
    exact hn ⟨l,by omega,selection r U ha l ne,ne⟩
  | zero => rw [map_zero, map_zero]
  | add _ _ _ _ a b => rw [map_add, map_add, a, b, add_zero]
  | smul c _ _ a => rw [map_smul, map_smul, a, smul_zero]

theorem detect (d : ℕ) : visible d (modeCount r U) ↔
    ∃ P ∈ room r.geometry.n d,
      berezin U 0 (order (twist _ Complex.I P)) ≠ berezin U 0 (order P) := by
  constructor
  · rintro ⟨a,b⟩
    obtain ⟨f,hf⟩ := first_probe r U ha
    refine ⟨probe f,raise b (probe_cost f),?_⟩
    rw [dichotomy r U ha, if_neg ((negative_iff r U ha).mpr a)]
    intro he
    apply hf
    linear_combination -he / 2
  · rintro ⟨P,hP,h⟩
    rw [dichotomy r U ha] at h
    split at h
    · exact (h rfl).elim
    · next hq =>
        refine ⟨(negative_iff r U ha).mp hq,le_of_not_gt fun b => h ?_⟩
        rw [above_ceiling r U ha hP b, neg_zero]

end OrderedIndex

#print axioms OrderedIndex.probe_cost
#print axioms OrderedIndex.first_slot
#print axioms OrderedIndex.detect
