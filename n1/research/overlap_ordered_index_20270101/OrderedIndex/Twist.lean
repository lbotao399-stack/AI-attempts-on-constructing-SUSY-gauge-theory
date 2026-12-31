import OrderedIndex.Polynomial

/-! An arbitrary nonzero complex axial parameter acts diagonally only before field ordering. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators Matrix ComplexConjugate
open LatticeGap LatticeDag LatticeDag.Ordered
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open XuGap.Sprint01
namespace OrderedIndex

variable {n : ℕ}

/-- Site independent, in the original four spin slots. -/
def twist (n : ℕ) (z : ℂ) : Obs n →ₐ[ℂ] Obs n :=
  FreeAlgebra.lift ℂ fun i => (z ^ signAt i) • FreeAlgebra.ι ℂ i

theorem twist_letter (z : ℂ) (i : Slot n) :
    twist n z (FreeAlgebra.ι ℂ i) = z ^ signAt i • FreeAlgebra.ι ℂ i := by
  rw [twist, FreeAlgebra.lift_ι_apply]

variable [NeZero n]

theorem twist_mon {z : ℂ} (hz : z ≠ 0) (l : List (Slot n)) :
    twist n z (Exchange.mon l) = z ^ degree l • Exchange.mon l := by
  induction l with
  | nil => rw [Exchange.mon_nil, map_one]; simp [degree]
  | cons i l ih =>
    have h : degree (i :: l) = signAt i + degree l := by simp [degree]
    rw [Exchange.mon_cons, map_mul, twist_letter, ih, h, zpow_add₀ hz,
      smul_mul_assoc, mul_smul_comm, smul_smul]

theorem axial_mon (r : ActualU1FiniteRegulator) (U : r.gaugeConfig)
    (h : gaugeDensity r.beta U ≠ 0) {z : ℂ} (hz : z ≠ 0) (l : List r.slots) :
    berezin U 0 (order (twist _ z (Exchange.mon l))) =
      z ^ indexValue r U * berezin U 0 (order (Exchange.mon l)) := by
  rw [twist_mon hz, map_smul, map_smul, smul_eq_mul, PairedWords.order_mon]
  by_cases hw : berezin U 0 (orderWord l) = 0
  · rw [hw, mul_zero, mul_zero]
  · rw [selection r U h l hw]

theorem axial (r : ActualU1FiniteRegulator) (U : r.gaugeConfig)
    (h : gaugeDensity r.beta U ≠ 0) {z : ℂ} (hz : z ≠ 0) (P : Obs r.geometry.n) :
    berezin U 0 (order (twist _ z P)) =
      z ^ indexValue r U * berezin U 0 (order P) := by
  induction Exchange.mem_mon P using Submodule.span_induction with
  | mem x hx => obtain ⟨l,rfl⟩ := hx; exact axial_mon r U h hz l
  | zero => simp only [map_zero, mul_zero]
  | add _ _ _ _ a b => simp only [map_add, a, b, mul_add]
  | smul c _ _ a => simp only [map_smul, a, smul_eq_mul]; ring

end OrderedIndex

#print axioms OrderedIndex.twist_letter
#print axioms OrderedIndex.twist_mon
#print axioms OrderedIndex.axial_mon
#print axioms OrderedIndex.axial
