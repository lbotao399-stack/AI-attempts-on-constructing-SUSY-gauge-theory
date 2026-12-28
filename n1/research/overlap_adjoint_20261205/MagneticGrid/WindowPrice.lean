import SquareWindows
import BoxCost

/-!
# Transverse comparison and both oriented full boxes
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 400000
set_option maxRecDepth 4000

open Module Submodule Finset
variable {n r m : ℕ} [NeZero n]
open XuGap.NativeFourier947 (stdChar_norm stdChar_star)
open XuGap.MagneticSpin947 (Spin)
open AddChar
variable {t d : ℕ} [NeZero r] [NeZero t]
variable (h : n=m*r) (g : n=d*t)

include h in
theorem compare_y (hm : m ≤ 2) (a : ZMod n) (i j : Bool) :
    movePrice (weigh (squareWeight (m:ZMod n) a i j)) (secondEdge r n) (plainStep n 1)
      (64*(n:ℝ)⁻¹) := by
  apply weigh_price (Equiv.addRight ((0,1),(0,0))) _
    (fun u : Box4 n => star (rowPhase r u.1.1)) (fun _ => by rw [norm_star,rowPhase_norm]) (by positivity)
  rintro ⟨⟨x,y⟩,z,t⟩
  simp only [squareWeight,Equiv.coe_addRight,Prod.fst_add,Prod.snd_add,add_zero]
  rw [mul_right_comm,←sub_mul,norm_mul]
  refine (mul_le_of_le_one_right (norm_nonneg _) (local_bound a j z t)).trans
    (allow_row _ _ _ _ _ (seam_chord_bound m hm n) ?_)
  have e : star (rowPhase r x) - 1 = star (rowPhase r x - 1) := by rw [star_sub,star_one]
  rw [e,norm_star]
  exact row_chord_bound x h hm

include g in
theorem compare_t (hd : d ≤ 2) (a : ZMod n) (i j : Bool) :
    movePrice (weigh (squareWeight a (-(d:ZMod n)) i j)) (fourthEdge t n) (plainStep n 3)
      (64*(n:ℝ)⁻¹) := by
  apply weigh_price (Equiv.addRight ((0,0),(0,1))) _
    (fun u : Box4 n => rowPhase t u.2.1) (fun _ => rowPhase_norm _) (by positivity)
  rintro ⟨⟨x,y⟩,z,l⟩
  simp only [squareWeight,Equiv.coe_addRight,Prod.fst_add,Prod.snd_add,add_zero]
  rw [mul_assoc,←mul_sub,norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (local_bound a i x y)).trans
    (allow_row _ _ _ _ _ ?_ (row_chord_bound z g hd))
  rw [char_conjugate_chord]
  exact seam_chord_bound d hd n

def uncharged (n : ℕ) [NeZero n] : Directions (Layer n) :=
  ![plainStep n 0,plainStep n 1,(plainStep n 2).symm,plainStep n 3]

def viewWeight (m d : ℕ) (i j : Bool) : Layer n →ₗ[ℂ] Layer n :=
  weigh (squareWeight (m:ZMod n) (-(d:ZMod n)) i j)

theorem compare_box (hm : m ≤ 2) (hd : d ≤ 2) (i j : Bool) :
    stepPrice (viewWeight m d i j) (boxSteps h g) (uncharged n) (64*(n:ℝ)⁻¹) := by
  intro l
  fin_cases l
  · exact compare_x (m:ZMod n) (-(d:ZMod n)) i j
  · exact compare_y h hm (-(d:ZMod n)) i j
  · exact inverse_move (compare_z (m:ZMod n) (-(d:ZMod n)) i j)
  · exact compare_t g hd (m:ZMod n) i j

theorem compare_oriented (hm : m ≤ 2) (hd : d ≤ 2) (i j b : Bool) :
    stepPrice (viewWeight m d i j) (oriented b (boxSteps h g))
      (oriented b (uncharged n)) (64*(n:ℝ)⁻¹) := by
  have a := compare_box h g hm hd i j
  cases b
  · exact a
  · intro l
    change movePrice _ (reverseTwo _ l) (reverseTwo _ l) _
    unfold reverseTwo
    split
    · exact inverse_move (a l)
    · exact a l

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.compare_y
#print axioms XuGap.MagneticGrid.compare_t
#print axioms XuGap.MagneticGrid.compare_box
#print axioms XuGap.MagneticGrid.compare_oriented
