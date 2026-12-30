import XuGap.TransportMark

/-! A finite family of local tests on one measurable history. -/
noncomputable section
namespace XuGap.LocalIndex
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open MeasureTheory
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}


structure Level (Ω : Type*) where
  count : ℕ
  test : ℕ → Mark Ω
  penalty : ℝ

def good (l : Level Ω) (x : Ω) :=
  ∀ i ∈ Finset.range l.count, (l.test i).cost x ≤ (l.test i).cap

def pool (l : Level Ω) (x : Ω) :=
  ∑ i ∈ Finset.range l.count, weight (l.test i) x

def bill (μ : Measure Ω) (l : Level Ω) :=
  ∀ i ∈ Finset.range l.count, priced μ (l.test i) l.penalty

def debit (l : Level Ω) := (l.count:ℝ) * Real.exp (-l.penalty)

variable {l : Level Ω}

omit [MeasurableSpace Ω] in
theorem pool_nonneg (l : Level Ω) (x : Ω) : 0 ≤ pool l x :=
  Finset.sum_nonneg (fun _ _ => (weight_pos _ _).le)

theorem bad_level (hb : bill μ l) {x : Ω} (hx : ¬good l x) :
    1 ≤ pool l x := by
  unfold good at hx
  push_neg at hx
  obtain ⟨i, hi, h⟩ := hx
  exact (weight_large (hb i hi) h).trans
    (Finset.single_le_sum (f := fun j => weight (l.test j) x)
      (fun _ _ => (weight_pos _ _).le) hi)

theorem pool_int (hb : bill μ l) : Integrable (pool l) μ :=
  integrable_finset_sum _ (fun i hi => weight_int (hb i hi))

theorem pool_bound (hb : bill μ l) :
    (∫ x, pool l x ∂μ) ≤ debit l := by
  unfold pool debit
  rw [integral_finset_sum _ (fun i hi => weight_int (hb i hi))]
  apply (Finset.sum_le_sum (fun i hi => weight_bound (hb i hi))).trans
  simp [nsmul_eq_mul]

#print axioms XuGap.LocalIndex.Level
#print axioms XuGap.LocalIndex.good
#print axioms XuGap.LocalIndex.pool
#print axioms XuGap.LocalIndex.bill
#print axioms XuGap.LocalIndex.debit
#print axioms XuGap.LocalIndex.pool_nonneg
#print axioms XuGap.LocalIndex.bad_level
#print axioms XuGap.LocalIndex.pool_int
#print axioms XuGap.LocalIndex.pool_bound

end XuGap.LocalIndex
end
