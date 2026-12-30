import NetBox

/-!
# Site signs whose edge values can all be read on the boundary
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

def parallel (z : Vertex w → ZMod 2) :=
  ∀ i x y, forward i x y → z x + z y = z (axis w i (x i).val) + z (axis w i (y i).val)

theorem parallel.zero (w : Fin d → ℕ) : parallel (w:=w) 0 := by
  intro i x y _
  rfl

theorem parallel.constant (w : Fin d → ℕ) (a : ZMod 2) : parallel (w:=w) (fun _ => a) :=
  fun _ _ _ _ => rfl

theorem parallel.axis_value (j : Fin d) (a : Fin (w j+1) → ZMod 2) :
    parallel (w:=w) (fun x => a (x j)) := by
  intro i x y h
  dsimp only
  by_cases g : j=i
  · subst j
    rw [axis_at,axis_at]
  rw [h.2 _ g,twice,(along_axis i h).2 _ g,twice]

theorem parallel.add {z t : Vertex w → ZMod 2} (a : parallel z) (b : parallel t) :
    parallel (z+t) := by
  intro i x y h
  simp only [Pi.add_apply]
  rw [add_add_add_comm,a _ _ _ h,b _ _ _ h,add_add_add_comm]

def turn (z : Vertex w → ZMod 2) (F : Frames w) : Frames w :=
  fun x => sign (z x)*F x

def flip (z : Vertex w → ZMod 2) (W : Field w) : Field w :=
  fun x y => sign (z x+z y)*W x y

theorem flip_gauge (z : Vertex w → ZMod 2) (W : Field w) (x y : Vertex w) :
    flip z W x y = sign (z x)*W x y*(sign (z y))⁻¹ := by
  rw [flip,sign_add,sign_inv,mul_assoc,sign_central (z y),mul_assoc]

theorem turn_link (z : Vertex w → ZMod 2) (F : Frames w) :
    pureLink (turn z F) = flip z (pureLink F) := by
  funext x y
  rw [pureLink,turn,turn,mul_inv_rev,sign_inv,←sign_central (z x),sign_central (z y),flip_gauge,pureLink,sign_inv]
  simp only [mul_assoc]

theorem turn_zero (F : Frames w) : turn 0 F = F := by
  ext x
  simp [turn,sign_zero]

theorem turn_add (z t : Vertex w → ZMod 2) (F : Frames w) :
    turn (z+t) F = turn z (turn t F) := by
  funext x
  simp only [turn,Pi.add_apply,sign_add,mul_assoc]

theorem turn_twice (z : Vertex w → ZMod 2) (F : Frames w) : turn z (turn z F) = F := by
  rw [←turn_add,show z+z=0 by funext x; exact twice (z x),turn_zero]

theorem flip_twice (z : Vertex w → ZMod 2) (W : Field w) : flip z (flip z W) = W := by
  funext x y
  simp only [flip,←mul_assoc,sign_self,one_mul]

theorem fit_turn (z : Vertex w → ZMod 2) (W : Field w) (r : ℝ) (F : Frames w) :
    fits (flip z W) r (turn z F) ↔ fits W r F := by
  simp only [fits,turn_link,flip,chord,chord_left]

theorem retain_turn (z : Vertex w → ZMod 2) (W : Field w) (r : ℝ) :
    (∃ F, fits (flip z W) r F) ↔ ∃ F, fits W r F := by
  constructor
  · rintro ⟨F,p⟩
    exact ⟨turn z F,(fit_turn z W r _).mp (by rwa [turn_twice])⟩
  rintro ⟨F,p⟩
  exact ⟨turn z F,(fit_turn z W r _).mpr p⟩

theorem test_turn (z : Vertex w → ZMod 2) (W : Field w) (r : ℝ) (F : Frames w) :
    boundary (flip z W) r (turn z F) ↔ boundary W r F := by
  simp only [boundary,turn_link,flip,chord,chord_left]

theorem orbit_unique (h : 2 ≤ d) {r : ℝ} (hr : r < 1) {W : Field w} {F : Frames w}
    {z t : Vertex w → ZMod 2} (a : parallel z) (b : parallel t)
    (p : boundary W r (turn z F)) (q : boundary W r (turn t F))
    {i : Fin d} {x y : Vertex w} (u : forward i x y) :
    pureLink (turn z F) x y = pureLink (turn t F) x y := by
  have p₀ := p i _ _ (along_axis i u) (axis_wall h i _)
  have q₀ := q i _ _ (along_axis i u) (axis_wall h i _)
  rw [turn_link,flip] at p₀ q₀
  rw [turn_link,turn_link,flip,flip,a i x y u,b i x y u,distinguish _ _ hr p₀ q₀]

end FixedNet
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.FixedNet.parallel.zero
#print axioms XuGap.MagneticGrid.FixedNet.parallel.constant
#print axioms XuGap.MagneticGrid.FixedNet.parallel.axis_value
#print axioms XuGap.MagneticGrid.FixedNet.parallel.add
#print axioms XuGap.MagneticGrid.FixedNet.flip_gauge
#print axioms XuGap.MagneticGrid.FixedNet.turn_link
#print axioms XuGap.MagneticGrid.FixedNet.turn_zero
#print axioms XuGap.MagneticGrid.FixedNet.turn_add
#print axioms XuGap.MagneticGrid.FixedNet.turn_twice
#print axioms XuGap.MagneticGrid.FixedNet.flip_twice
#print axioms XuGap.MagneticGrid.FixedNet.fit_turn
#print axioms XuGap.MagneticGrid.FixedNet.retain_turn
#print axioms XuGap.MagneticGrid.FixedNet.test_turn
#print axioms XuGap.MagneticGrid.FixedNet.orbit_unique
