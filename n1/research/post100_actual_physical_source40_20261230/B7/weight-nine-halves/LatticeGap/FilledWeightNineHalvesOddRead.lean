import LatticeGap.FilledWeightNineHalvesContact
/-! Actual cubic epsilon sum and all three odd top types vanish under the
one undivided finite Berezin expectation, as do the lower one-slot types. -/
noncomputable section
open scoped BigOperators Matrix
open MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01 XuGap.ActualFiniteBerezinU01
namespace LatticeGap.FilledWeightNineHalves
open FilledCentered FilledWeightSevenHalvesOddRead
variable {n : ℕ} [NeZero n]

def cubicSinglet (α β γ : Fin 4) : Raw :=
  cubicRaw α β γ 0 1 2 + cubicRaw α β γ 1 2 0 + cubicRaw α β γ 2 0 1 -
  cubicRaw α β γ 0 2 1 - cubicRaw α β γ 1 0 2 - cubicRaw α β γ 2 1 0

def fdSinglet (ρ σ μ α : Fin 4) : Raw := ∑ c : Fin 3, fdRaw ρ σ μ α c
def dfSinglet (ρ σ μ α : Fin 4) : Raw := ∑ c : Fin 3, dfRaw ρ σ μ α c

theorem cubicSinglet_no_contact (a : ℝ) (ha : 0 < a) (U : Config n) (x : Site n)
    (α β γ : Fin 4) :
    centeredPolyAt a U x (cubicSinglet α β γ) = polyAt a U x (cubicSinglet α β γ) := by
  simp only [cubicSinglet,map_add,map_sub]
  repeat rw [cubic_no_contact a ha _ _ _ _ _ _ _ _ (by decide) (by decide) (by decide)]

theorem fdSinglet_no_contact (a : ℝ) (ha : 0 < a) (U : Config n) (x : Site n)
    (ρ σ μ α : Fin 4) :
    centeredPolyAt a U x (fdSinglet ρ σ μ α) = polyAt a U x (fdSinglet ρ σ μ α) := by
  simp [fdSinglet,fd_no_contact _ ha]

theorem dfSinglet_no_contact (a : ℝ) (ha : 0 < a) (U : Config n) (x : Site n)
    (ρ σ μ α : Fin 4) :
    centeredPolyAt a U x (dfSinglet ρ σ μ α) = polyAt a U x (dfSinglet ρ σ μ α) := by
  simp [dfSinglet,df_no_contact _ ha]

theorem threeSlot_read_zero (U : Config n) (m : ℝ) (f : Fin 3 → Slot n → ℂ) :
    fieldWord U m 3 f = 0 := by
  unfold fieldWord
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hp : 0 < n^4 := pow_pos hn _
  apply ordered_odd_zero
  · rw [slotCount_eq]; omega
  · rw [slotCount_eq]; omega

theorem berezin_three_generators_zero (U : Config n) (m : ℝ) (i j k : Slot n) :
    berezin U m (FreeAlgebra.ι ℂ i * (FreeAlgebra.ι ℂ j * FreeAlgebra.ι ℂ k)) = 0 := by
  change Finsupp.linearCombination ℂ _
    (FreeAlgebra.equivMonoidAlgebraFreeMonoid
      (FreeAlgebra.ι ℂ i * (FreeAlgebra.ι ℂ j * FreeAlgebra.ι ℂ k))) = _
  simp only [map_mul]
  have h (i : Slot n) : FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := ℂ) (X := Slot n)
      (FreeAlgebra.ι ℂ i) = Finsupp.single (FreeMonoid.of i) 1 := by
    simp [FreeAlgebra.equivMonoidAlgebraFreeMonoid]
  simp [h,MonoidAlgebra.single_mul_single,threeSlot_read_zero]

theorem threeRow_read_zero (U : Config n) (m : ℝ) (f g h : NativeRow n) :
    berezin U m (row f * (row g * row h)) = 0 := by
  simp [row,Finset.sum_mul,Finset.mul_sum,smul_mul_assoc,mul_smul_comm,smul_smul,
    map_sum,map_smul,berezin_three_generators_zero]

theorem cubic_read_zero (a : ℝ) (ha : 0 < a) (U : Config n) (m : ℝ) (x : Site n)
    (α β γ : Fin 4) (c d e : Fin 3) (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e) :
    berezin U m (polyAt a U x (cubicRaw α β γ c d e)) = 0 := by
  rw [← cubic_no_contact a ha _ _ _ _ _ _ _ _ hcd hce hde,cubicRaw,centeredPolyAt_monomial]
  have h := triple_contact_free (FilledWeightThree.unitRow x α c)
    (FilledWeightThree.unitRow x β d) (FilledWeightThree.unitRow x γ e)
    (unit_contact_different_color x α β c d hcd)
    (unit_contact_different_color x α γ c e hce)
    (unit_contact_different_color x β γ d e hde)
  simp only [FilledWeightThree.unitRow,mul_assoc] at h
  simp [centeredWordAt,gaugeFactor,spinFactor,spinDiffs,h,threeRow_read_zero]

theorem fd_read_zero (a : ℝ) (ha : 0 < a) (U : Config n) (m : ℝ) (x : Site n)
    (ρ σ μ α : Fin 4) (c : Fin 3) :
    berezin U m (polyAt a U x (fdRaw ρ σ μ α c)) = 0 := by
  rw [← fd_no_contact a ha, fdRaw,centeredPolyAt_monomial]
  simp [centeredWordAt,gaugeFactor,spinFactor,ordinaryCentered_single,bareRow_read_zero]

theorem df_read_zero (a : ℝ) (ha : 0 < a) (U : Config n) (m : ℝ) (x : Site n)
    (ρ σ μ α : Fin 4) (c : Fin 3) :
    berezin U m (polyAt a U x (dfRaw ρ σ μ α c)) = 0 := by
  rw [← df_no_contact a ha, dfRaw,centeredPolyAt_monomial]
  simp [centeredWordAt,gaugeFactor,spinFactor,ordinaryCentered_single,bareRow_read_zero]

theorem cubicSinglet_read_zero (a : ℝ) (ha : 0 < a) (U : Config n) (m : ℝ)
    (x : Site n) (α β γ : Fin 4) :
    berezin U m (polyAt a U x (cubicSinglet α β γ)) = 0 := by
  simp only [cubicSinglet,map_add,map_sub]
  repeat rw [cubic_read_zero a ha _ _ _ _ _ _ _ _ _ (by decide) (by decide) (by decide)]
  simp

theorem fdSinglet_read_zero (a : ℝ) (ha : 0 < a) (U : Config n) (m : ℝ)
    (x : Site n) (ρ σ μ α : Fin 4) :
    berezin U m (polyAt a U x (fdSinglet ρ σ μ α)) = 0 := by
  simp [fdSinglet,fd_read_zero _ ha]

theorem dfSinglet_read_zero (a : ℝ) (ha : 0 < a) (U : Config n) (m : ℝ)
    (x : Site n) (ρ σ μ α : Fin 4) :
    berezin U m (polyAt a U x (dfSinglet ρ σ μ α)) = 0 := by
  simp [dfSinglet,df_read_zero _ ha]

#print axioms cubicSinglet_no_contact
#print axioms fdSinglet_no_contact
#print axioms dfSinglet_no_contact
#print axioms threeSlot_read_zero
#print axioms berezin_three_generators_zero
#print axioms threeRow_read_zero
#print axioms cubic_read_zero
#print axioms fd_read_zero
#print axioms df_read_zero
#print axioms cubicSinglet_read_zero
#print axioms fdSinglet_read_zero
#print axioms dfSinglet_read_zero
end LatticeGap.FilledWeightNineHalves
end
