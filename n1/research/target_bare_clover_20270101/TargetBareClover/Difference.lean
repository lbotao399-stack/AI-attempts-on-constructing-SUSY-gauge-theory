import TargetBareClover.Circle
import TargetBareClover.OnLattice

/-! A continuous discrepancy on the fine torus. Every neighbourhood of the free field contains a strict discrepancy. -/

namespace TargetBareClover
open TargetReconstruction Paper
open TargetReconstruction.BareTurned
noncomputable section

open Filter
open scoped Topology
variable {n : ℕ+} (x : Lattice n) (i j : Fin 4)

def delta (a : Fin 3) (U : GaugeField (n*2)) : ℂ :=
  fieldStrength U x i j a - clover (seenLinks x U) i j a

theorem colour_cont (a : Fin 3) : Continuous (signal a) :=
  (Continuous.matrix_trace (continuous_const.mul continuous_subtype_val)).div_const _

theorem face_cont (s t : Bool) :
    Continuous (fun U : GaugeField (n*2) => face (seenLinks x U) i j s t) := by
  cases s <;> cases t <;> simp only [face,path,edge,seenLinks,if_true,
    Bool.false_eq_true,if_false] <;> fun_prop

theorem delta_cont (a : Fin 3) : Continuous (delta x i j a) := by
  have h := fun s t => (colour_cont a).comp (face_cont x i j s t)
  change Continuous (fun U => delta x i j a U)
  simp only [delta,← literal_colour,clover]
  exact (h true true).sub ((((h true true).sub (h true false)).sub (h false true) |>.add
    (h false false)).div_const _)

theorem moves :
    Tendsto (fun t => finePulse x i j (circle t)) (𝓝[>] (0 : ℝ)) (𝓝 (trivialField (n*2))) := by
  have h : Continuous (fun t => finePulse x i j (circle t)) := by
    apply continuous_pi
    intro k
    unfold finePulse
    split_ifs
    · exact circle_cont
    · exact continuous_const
  have e : finePulse x i j (circle 0) = trivialField (n*2) := by
    funext k
    simp [finePulse,circle_zero,trivialField]
  exact (e ▸ h.tendsto 0 : Tendsto _ _ (𝓝 (trivialField (n*2)))).mono_left
    nhdsWithin_le_nhds

theorem moves_ne (hn : 2 ≤ n.val) (ij : i < j) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), delta x i j 2 (finePulse x i j (circle t)) ≠ 0 := by
  filter_upwards [self_mem_nhdsWithin,
    (gt_mem_nhds Real.pi_pos : Set.Iio Real.pi ∈ 𝓝 (0 : ℝ)).filter_mono
      nhdsWithin_le_nhds] with t ht hp
  rw [delta,local_error hn x i j _ ij,circle_signal]
  have h := (Real.sin_pos_of_pos_of_lt_pi ht hp).ne'
  exact div_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr h)) (by norm_num)

end
end TargetBareClover

#print axioms TargetBareClover.delta
#print axioms TargetBareClover.colour_cont
#print axioms TargetBareClover.face_cont
#print axioms TargetBareClover.delta_cont
#print axioms TargetBareClover.moves
#print axioms TargetBareClover.moves_ne
