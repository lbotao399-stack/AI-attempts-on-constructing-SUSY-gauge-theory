import LatticeGap.FilledWeightSevenHalvesDictionary

/-! Actual bare odd one-slot current reads exactly zero under original U01
Berezin, independent of any gauge field, mass or selected coefficient value.
No physical normalization or odd nonzero source is inferred. -/
noncomputable section
open scoped BigOperators
open MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFiniteBerezinU01
namespace LatticeGap.FilledWeightSevenHalvesOddRead
open FilledWeightSevenHalves FilledCentered
variable {n : ℕ} [NeZero n]

theorem oneSlot_read_zero (U : Config n) (m : ℝ) (f : Fin 1 → Slot n → ℂ) :
    fieldWord U m 1 f = 0 := by
  unfold fieldWord
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hp : 0 < n^4 := pow_pos hn _
  apply ordered_odd_zero
  · rw [slotCount_eq]; omega
  · rw [slotCount_eq]; omega

theorem berezin_generator_zero (U : Config n) (m : ℝ) (i : Slot n) :
    berezin U m (FreeAlgebra.ι ℂ i) = 0 := by
  change Finsupp.linearCombination ℂ _
    (FreeAlgebra.equivMonoidAlgebraFreeMonoid (FreeAlgebra.ι ℂ i)) = _
  have h : FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := ℂ) (X := Slot n)
      (FreeAlgebra.ι ℂ i) = Finsupp.single (FreeMonoid.of i) 1 := by
    simp [FreeAlgebra.equivMonoidAlgebraFreeMonoid]
  rw [h]
  simp [oneSlot_read_zero]

theorem bareRow_read_zero (U : Config n) (m : ℝ) (f : NativeRow n) :
    berezin U m (row f) = 0 := by
  unfold row
  simp only [map_sum,map_smul,berezin_generator_zero,smul_zero,Finset.sum_const_zero]

theorem pair_read_zero (a : ℝ) (ha : 0 < a) (U : Config n) (m : ℝ) (x : Site n)
    (ρ σ α : Fin 4) (c : Fin 3) :
      berezin U m (polyAt a U x (pairRaw ρ σ α c)) = 0 := by
  rw [← pair_no_contact a ha,pairRaw,centeredPolyAt_monomial]
  simp [centeredWordAt,gaugeFactor,spinFactor,ordinaryCentered_single,bareRow_read_zero]

theorem selected_read_zero (a : ℝ) (ha : 0 < a) (U : Config n) (m : ℝ) (x : Site n)
    (z : CurrentIndex → ℂ) : berezin U m (polyAt a U x (selectedRaw z)) = 0 := by
  simp [selectedRaw,currentRaw,map_sum,map_smul,pair_read_zero _ ha]

/-- Actual finite site-smear of the concrete selected current coefficient
vector, with the actual prescribed site profile values. -/
def currentSmear (a : ℝ) (U : Config n) (f : Site n → ℂ)
    (z : CurrentIndex → ℂ) : Obs n :=
  ∑ x, (((a^4 : ℝ):ℂ)*f x) • polyAt a U x (selectedRaw z)

theorem actual_odd_mean_zero (a : ℝ) (ha : 0 < a) (β m : ℝ)
    (f : Site n → ℂ) (z : CurrentIndex → ℂ) :
    expect β m (fun U => currentSmear a U f z) = 0 := by
  unfold expect currentSmear
  simp [map_sum,map_smul,selected_read_zero _ ha]

#print axioms oneSlot_read_zero
#print axioms berezin_generator_zero
#print axioms bareRow_read_zero
#print axioms pair_read_zero
#print axioms selected_read_zero
#print axioms actual_odd_mean_zero
end LatticeGap.FilledWeightSevenHalvesOddRead
end
