import NetPick

/-!
# Recovering positive and negative tests of the same absolute list after a change of lift
-/
noncomputable section
open scoped Matrix Matrix.L2OpNorm
open Finset
namespace XuGap.MagneticGrid
namespace FixedNet
open XuGap.ActualFiniteSU2OverlapU01 (SU2 fundamental gaugeHaar)
open XuGap.ActualU1GaugeAdmissionU01 (fund_mul fund_norm_one)
open XuGap.NativePTransitions947
open XuGap.NativePSU2947
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 4000

variable {d : ℕ} {w : Fin d → ℕ}
open scoped Classical
variable {W : Field w} {r s : ℝ} {F : Frames w} {L : List (Frames w)}
    {z t : Vertex w → ZMod 2}

theorem permutes (p : parallel z) :
    parallel (z+t) ↔ parallel t := by
  constructor
  · intro q
    have h := p.add q
    rw [←add_assoc,show z+z=0 by funext x; exact twice (z x),zero_add] at h
    exact h
  exact p.add

theorem test_at (z t : Vertex w → ZMod 2) :
    boundary (flip z W) r (turn t F) ↔ boundary W r (turn (z+t) F) := by
  rw [turn_add,←test_turn z,flip_twice]

theorem failure_at (z t : Vertex w → ZMod 2) :
    (¬boundary (flip z W) r (turn t F)) ↔ ¬boundary W r (turn (z+t) F) :=
  not_congr (test_at z t)

theorem all_orbits (q : parallel z) (L : List (Frames w)) :
    hasFit (flip z W) r (ordered L) ↔ hasFit W r (ordered L) := by
  induction L with
  | nil => simp [ordered,hasFit]
  | cons f L ih =>
    have g : ordered (f::L) = variants f ++ ordered L := List.flatMap_cons
    rw [g,hasFit.append,hasFit.append,variant_hit q,ih]

def firstTrue (p : Frames w → Prop) : List (Frames w) → Frames w
  | [] => fun _ => 1
  | f::l => if p f then f else firstTrue p l

theorem recover_first (z : Vertex w → ZMod 2) (L : List (Frames w)) :
    first (flip z W) r L = firstTrue (fun f => boundary W r (turn z f)) L := by
  induction L with
  | nil => rfl
  | cons f L ih =>
    have e : boundary (flip z W) r f ↔ boundary W r (turn z f) := by
      rw [←test_turn z,flip_twice]
    rw [first,firstTrue,ih]
    simp only [e]

end FixedNet
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.FixedNet.permutes
#print axioms XuGap.MagneticGrid.FixedNet.test_at
#print axioms XuGap.MagneticGrid.FixedNet.failure_at
#print axioms XuGap.MagneticGrid.FixedNet.all_orbits
#print axioms XuGap.MagneticGrid.FixedNet.recover_first
