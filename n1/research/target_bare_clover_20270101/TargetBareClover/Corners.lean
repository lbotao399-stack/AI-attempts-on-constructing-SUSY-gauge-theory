import TargetBareClover.South
import TargetBareClover.Difference

/-! Two perturbations tending to the free gauge field. The first is read by the forward face and the second is invisible there. -/

namespace TargetBareClover
open TargetReconstruction Paper
open TargetReconstruction.BareTurned
noncomputable section

open Filter
open scoped Topology
variable {n : ℕ+} (hn : 2 ≤ n.val) (x : Lattice n) (i j : Fin 4) (g : SU2)

def lower : GaugeField (n*2) :=
  fun e => if e = (seenPoint x (south i j),j) then g⁻¹ else 1

theorem lower_moves :
    Tendsto (fun t => lower x i j (circle t)) (𝓝[>] (0 : ℝ)) (𝓝 (trivialField (n*2))) := by
  have h : Continuous (fun t => lower x i j (circle t)) := by
    apply continuous_pi
    intro k
    unfold lower
    split_ifs
    · exact circle_cont.inv
    · exact continuous_const
  have e : lower x i j (circle 0) = trivialField (n*2) := by
    funext k
    simp [lower,circle_zero,trivialField]
  exact (e ▸ h.tendsto 0 : Tendsto _ _ (𝓝 (trivialField (n*2)))).mono_left
    nhdsWithin_le_nhds

include hn

theorem lower_on {y : Point} (h : window y) (k : Fin 4) :
    seenLinks x (lower x i j g) (y,k) = reversePulse i j g (y,k) := by
  have d : window (south i j) := window_back i j false
  change lower x i j g (seenPoint x y,k) = _
  simp only [lower,Prod.mk.injEq,window_injective hn x h d,reversePulse]

theorem lower_path (k l : Fin 4) (s t : Bool) :
    path (seenLinks x (lower x i j g)) k l s t = path (reversePulse i j g) k l s t := by
  have h : window 1 := by intro r; simp
  have d : window (1 - Pi.single k 1) := by
    change window (1 + displacement k false)
    exact window_at k false
  have a : edge (seenLinks x (lower x i j g)) 1 k s =
      edge (reversePulse i j g) 1 k s := by
    cases s
    · exact congrArg Inv.inv (lower_on hn x i j g d k)
    · exact lower_on hn x i j g h k
  rw [path,path,a]
  congr 1
  cases t
  · exact congrArg Inv.inv (lower_on hn x i j g (window_back k l s) l)
  · exact lower_on hn x i j g (window_at k s) l

theorem lower_loop (k l : Fin 4) (s t : Bool) :
    face (seenLinks x (lower x i j g)) k l s t = face (reversePulse i j g) k l s t := by
  rw [face,lower_path hn,lower_path hn]
  rfl


omit hn
theorem small_circle :
    ∀ᶠ t in 𝓝[>] (0:ℝ), signal 2 (circle t) ≠ 0 := by
  filter_upwards [self_mem_nhdsWithin,
    (gt_mem_nhds Real.pi_pos : Set.Iio Real.pi ∈ 𝓝 (0 : ℝ)).filter_mono
      nhdsWithin_le_nhds] with t ht hp
  rw [circle_signal]
  exact Complex.ofReal_ne_zero.mpr (Real.sin_pos_of_pos_of_lt_pi ht hp).ne'

end
end TargetBareClover

#print axioms TargetBareClover.lower
#print axioms TargetBareClover.lower_moves
#print axioms TargetBareClover.lower_on
#print axioms TargetBareClover.lower_path
#print axioms TargetBareClover.lower_loop
#print axioms TargetBareClover.small_circle
