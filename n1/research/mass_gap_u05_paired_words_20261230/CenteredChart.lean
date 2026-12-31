import PairedWords.HalfPeriod
import LatticeMove.Grid

/-! Re-express the link reflection in the actual Euclidean coordinates. Axis 3 is time. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function GoT MeasureTheory
open LatticeGap hiding Good
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag.BoundsSplit
variable {tr : Trajectory} {k : ℕ}
open LatticeMove
open TwistedVacuum
variable (tr : Trajectory) (i N : ℕ) (μ : Fin 4)

def normal (μ : Fin 4) (t : ℝ) : E4 :=
  (WithLp.equiv 2 (Fin 4 → ℝ)).symm fun ν => if μ = ν then t else 0

theorem normal_apply (t : ℝ) (ν : Fin 4) : normal μ t ν = if μ = ν then t else 0 := rfl

theorem normal_cont : Continuous (normal μ) := by
  refine (PiLp.continuous_equiv_symm 2 (fun _ : Fin 4 => ℝ)).comp (continuous_pi ?_)
  intro ν
  by_cases e : μ = ν
  · simp only [if_pos e]
    exact continuous_id
  · simp only [if_neg e]
    exact continuous_const

def delta (tr : Trajectory) (μ : Fin 4) (N : ℕ) := normal μ (-tr.a N / 2)

theorem delta_limit : Tendsto (delta tr μ) atTop (𝓝 0) := by
  have e : normal μ 0 = 0 := by ext ν; simp [normal_apply]
  have ht : Tendsto (fun N => -tr.a N / 2) atTop (𝓝 0) := by
    simpa using tr.a_lim.neg.div_const 2
  simpa only [e] using ((normal_cont μ).tendsto _).comp ht

def position (x : Site (tr.size i N)) := tr.pos i N x - delta tr μ N

theorem position_axis (x : Site (tr.size i N)) :
    position tr i N μ x μ =
      tr.a N * ((coord x (μ-1)).val - (tr.size i N : ℝ)/2 + 1/2) := by
  change tr.pos i N x μ - delta tr μ N μ = _
  rw [pos_apply,delta,normal_apply,if_pos rfl]
  ring

theorem position_reflect (x : Site (tr.size i N)) :
    position tr i N μ (reflect (μ - 1) x) =
      LatticeDag.BoundsSplit.flip μ (position tr i N μ x) := by
  ext ν
  rw [flip_apply]
  by_cases e : ν = μ
  · subst ν
    rw [if_pos rfl,position_axis,position_axis,reflected_val,Nat.cast_sub
      (show (coord x (μ-1)).val + 1 ≤ tr.size i N from (coord x (μ-1)).isLt)]
    push_cast
    ring
  · have he : μ - 1 ≠ ν - 1 := by simpa using (Ne.symm e)
    rw [if_neg e]
    change tr.pos i N _ ν - delta tr μ N ν = tr.pos i N x ν - delta tr μ N ν
    rw [pos_apply,pos_apply,coord_reflect,if_neg he]

#print axioms PairedWords.normal
#print axioms PairedWords.normal_apply
#print axioms PairedWords.normal_cont
#print axioms PairedWords.delta
#print axioms PairedWords.delta_limit
#print axioms PairedWords.position
#print axioms PairedWords.position_axis
#print axioms PairedWords.position_reflect

end PairedWords
end
