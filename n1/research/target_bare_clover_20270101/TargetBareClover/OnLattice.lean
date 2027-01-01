import TargetBareClover.Window

/-! The forward measurement and the centered one on the actual finite torus, for a perturbation of a single fine link. -/

namespace TargetBareClover
open TargetReconstruction Paper
open TargetReconstruction.BareTurned
noncomputable section

variable {n : ℕ+} (hn : 2 ≤ n.val) (x : Lattice n) (i j : Fin 4) (g : SU2)
include hn

theorem local_path (k l : Fin 4) (s t : Bool) :
    path (seenLinks x (finePulse x i j g)) k l s t = path (pulse i j g) k l s t := by
  have h : window 1 := by intro r; simp
  have d : window (1 - Pi.single k 1) := by
    change window (1 + displacement k false)
    exact window_at k false
  have a : edge (seenLinks x (finePulse x i j g)) 1 k s =
      edge (pulse i j g) 1 k s := by
    cases s
    · exact congrArg Inv.inv (pulse_on hn x i j g d k)
    · exact pulse_on hn x i j g h k
  rw [path,path,a]
  congr 1
  cases t
  · exact congrArg Inv.inv (pulse_on hn x i j g (window_back k l s) l)
  · exact pulse_on hn x i j g (window_at k s) l

theorem local_loop (k l : Fin 4) (s t : Bool) :
    face (seenLinks x (finePulse x i j g)) k l s t = face (pulse i j g) k l s t := by
  rw [face,local_path hn,local_path hn]
  rfl

theorem local_clover (k l : Fin 4) (a : Fin 3) :
    clover (seenLinks x (finePulse x i j g)) k l a = clover (pulse i j g) k l a := by
  simp only [clover,local_loop hn]

theorem local_forward (ij : i < j) (a : Fin 3) :
    fieldStrength (finePulse x i j g) x i j a = signal a g := by
  rw [← literal_colour,local_loop hn,pulse_signal ij ij]
  simp

theorem local_error (ij : i < j) (a : Fin 3) :
    fieldStrength (finePulse x i j g) x i j a -
      clover (seenLinks x (finePulse x i j g)) i j a = 3 * signal a g / 4 := by
  rw [local_forward hn x i j g ij,local_clover hn,pulse_clover ij ij,if_pos ⟨rfl,rfl⟩]
  ring

end
end TargetBareClover

#print axioms TargetBareClover.local_path
#print axioms TargetBareClover.local_loop
#print axioms TargetBareClover.local_clover
#print axioms TargetBareClover.local_forward
#print axioms TargetBareClover.local_error
