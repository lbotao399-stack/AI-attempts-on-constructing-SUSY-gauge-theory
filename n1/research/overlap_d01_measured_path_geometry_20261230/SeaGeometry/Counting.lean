import SeaGeometry.Flatten

/-! The pointwise counting estimate uses the multiplicity of a physical endpoint and spin across the entire list. It does not average the gauge field. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaGeometry

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
variable {n : ℕ} [NeZero n] {ι κ : Type*} (T : Roster n ι κ)

def outputKey (i : PairIx ι κ) : Site n × Fin 4 :=
  ((T.ways i.1 i.2).stop,(T.ways i.1 i.2).spin)

def visible (j : Slot n) : Finset (PairIx ι κ) :=
  (indices T).filter fun i => outputKey T i = (j.1,j.2.1)

def overlap (L : ℕ) : Prop := ∀ j, (visible T j).card ≤ L

theorem unique_output (h : Set.InjOn (outputKey T) (indices T)) : overlap T 1 := by
  intro j
  apply Finset.card_le_one.mpr
  intro i hi k hk
  obtain ⟨hi',he⟩ := Finset.mem_filter.mp hi
  obtain ⟨hk',hf⟩ := Finset.mem_filter.mp hk
  exact h hi' hk' (he.trans hf.symm)

theorem off_support (U : Config n) (j : Slot n)
    (i : PairIx ι κ) (hi : i ∈ indices T) (h : i ∉ visible T j) : summand T U i j = 0 := by
  have he : ¬ (j.1 = (T.ways i.1 i.2).stop ∧ (T.ways i.1 i.2).spin = j.2.1) :=
    fun h' => h (Finset.mem_filter.mpr ⟨hi,Prod.ext h'.1.symm h'.2⟩)
  simp only [summand,Pi.smul_apply,ray,SeaRoots.segment,slotRow,if_neg he,smul_zero]

theorem counting_norm {L : ℕ} (hl : overlap T L) (U : Config n) :
    ‖col (assembled T U)‖^2 ≤ (L:ℝ) * ∑ w ∈ indices T, ‖coeff T w‖^2 := by
  rw [flatten]
  have h := overlap_bound (summand T U) (visible T)
    (fun _ => Finset.filter_subset _ _) (off_support T U) hl
  simpa only [summand_sq] using h

theorem pointwise {B L : ℕ} {W a : ℝ} (h : Plan T B W a)
    (hl : overlap T L) (U : Config n) :
    ‖col (assembled T U)‖ ≤ Real.sqrt (L*W*a) := by
  refine Real.le_sqrt_of_sq_le ?_
  rw [mul_assoc]
  exact (counting_norm T hl U).trans (mul_le_mul_of_nonneg_left (coeff_sum T h)
    (Nat.cast_nonneg _))

#print axioms XuGap.SeaGeometry.outputKey
#print axioms XuGap.SeaGeometry.visible
#print axioms XuGap.SeaGeometry.overlap
#print axioms XuGap.SeaGeometry.unique_output
#print axioms XuGap.SeaGeometry.off_support
#print axioms XuGap.SeaGeometry.counting_norm
#print axioms XuGap.SeaGeometry.pointwise

end XuGap.SeaGeometry
