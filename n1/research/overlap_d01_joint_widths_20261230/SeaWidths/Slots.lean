import SeaWidths.Collection

/-! Pointwise budget for a list with repeated keys. An injective assignment within each output fiber suffices. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaWidths

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots SeaGeometry
variable {s : ActualU1ResidualStage} (hs : 0 < s.rho)
    {ι κ : Type*} {T : Roster s.reference.geometry.n ι κ} {W : ℝ}
    {B r : ι → ℕ} {P : ι → ℝ}

theorem row_sum (h : Collection s T B r P W) :
    ∑ w ∈ indices T, ‖coeff T w‖^2 ≤ W * s.reference.spacing := by
  rw [indices,Finset.sum_sigma]
  refine le_trans (Finset.sum_le_sum ?_) h.weight
  intro i hi
  simp only [coeff,norm_mul,mul_pow,← Finset.mul_sum]
  exact mul_le_of_le_one_right (sq_nonneg _) (h.inner i hi)

theorem on_draw (h : Collection s T B r P W) {L : ℕ} (hl : overlap T L)
    (U : Config s.reference.geometry.n) :
    ‖col (assembled T U)‖ ≤ Real.sqrt (L * W * s.reference.spacing) := by
  refine Real.le_sqrt_of_sq_le ?_
  rw [mul_assoc]
  exact (counting_norm T hl U).trans
    (mul_le_mul_of_nonneg_left (row_sum h) (Nat.cast_nonneg _))

theorem covered {n : ℕ} [NeZero n] {T : Roster n ι κ}
    {δ : Type*} (tag : PairIx ι κ → δ) (J : Finset δ)
    (hm : ∀ p ∈ indices T, tag p ∈ J)
    (hu : ∀ p ∈ indices T, ∀ q ∈ indices T, outputKey T p = outputKey T q →
      tag p = tag q → p = q) : overlap T J.card := by
  intro j
  refine Finset.card_le_card_of_injOn tag ?_ ?_
  · intro p hp
    exact hm p (Finset.mem_filter.mp hp).1
  · intro p hp q hq he
    obtain ⟨hp',ep⟩ := Finset.mem_filter.mp hp
    obtain ⟨hq',eq⟩ := Finset.mem_filter.mp hq
    exact hu p hp' q hq' (ep.trans eq.symm) he

theorem key_count {n : ℕ} [NeZero n] {T : Roster n ι κ}
    {δ : Type*} (tag : ι → δ) (J : Finset δ)
    (hm : ∀ i ∈ T.roots, tag i ∈ J)
    (hu : ∀ i ∈ T.roots, ∀ k ∈ T.roots, T.key i = T.key k →
      tag i = tag k → i = k) (a) :
    (T.roots.filter (fun i => T.key i = a)).card ≤ J.card := by
  refine Finset.card_le_card_of_injOn tag ?_ ?_
  · intro i hi
    exact hm i (Finset.mem_filter.mp hi).1
  · intro i hi k hk he
    obtain ⟨hi',ei⟩ := Finset.mem_filter.mp hi
    obtain ⟨hk',ek⟩ := Finset.mem_filter.mp hk
    exact hu i hi' k hk' (ei.trans ek.symm) he

#print axioms XuGap.SeaWidths.row_sum
#print axioms XuGap.SeaWidths.on_draw
#print axioms XuGap.SeaWidths.covered
#print axioms XuGap.SeaWidths.key_count

end XuGap.SeaWidths
