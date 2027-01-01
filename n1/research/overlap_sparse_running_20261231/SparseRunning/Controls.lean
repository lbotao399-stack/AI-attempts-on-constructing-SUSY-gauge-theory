import SparseRunning.CommonBlock
import SparseRunning.HighTests

/-! Two scope checks on scalar arrays. One diagonal can fake the entire signal. Even a genuine block signal need not tend to zero along every scale. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped ENNReal
open LatticeDag LatticeDag.Flow

namespace SparseRunning

def pulses (m : ℕ) : ℂ := if m % 22 = 21 then 1 else 0

theorem vanishing : Blocks 21 pulses := by
  have h : Tendsto (fun n : ℕ => 22*n) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun n => by dsimp; omega) tendsto_id
  refine ⟨_,h,fun k hk => tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_)⟩
  exact (if_neg (by omega : (22*n+k)%22 ≠ 21)).symm

theorem pulse_test : TraceTest 21 pulses ∧ ¬ Tendsto pulses atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => 22*n+21) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun n => by dsimp; omega) tendsto_id
  have u (n : ℕ) : pulses (22*n+21) = 1 := if_pos (by omega)
  refine ⟨⟨vanishing,lower h one_pos (k := 0) ?_⟩, ?_⟩
  · exact Eventually.of_forall fun n => by simp [u]
  · intro z
    have p : Tendsto (fun _ : ℕ => (1 : ℂ)) atTop (𝓝 0) :=
      (z.comp h).congr' (Eventually.of_forall u)
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds p)

def diagonalOnly (m i N : ℕ) : ℂ := if N = i then pulses m else 0

theorem diagonal_trap : (∀ i, TraceTest 21 (fun m => diagonalOnly m i i)) ∧
    Successive diagonalOnly (fun _ => 0) ∧ ¬ HighTests diagonalOnly := by
  have t : Successive diagonalOnly (fun _ => 0) := by
    intro m
    refine ⟨fun _ => 0,Eventually.of_forall fun i => ?_,tendsto_const_nhds⟩
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop i] with N h
    exact (if_neg h.ne').symm
  refine ⟨fun i => ?_,t,fun k => (high_iff t).mp k ?_⟩
  · simpa only [diagonalOnly, if_true] using pulse_test.1
  · exact ⟨0,1/2,by norm_num,by norm_num,by simp⟩

end SparseRunning

#print axioms SparseRunning.vanishing
#print axioms SparseRunning.pulse_test
#print axioms SparseRunning.diagonal_trap
