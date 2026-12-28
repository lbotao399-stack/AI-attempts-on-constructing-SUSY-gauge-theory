import MaskShift
import WeightedView

/-!
# Four localizations and the two crossing rows
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Module Submodule Finset
variable {n r m : ℕ} [NeZero n]
open XuGap.NativeFourier947 (stdChar_norm stdChar_star)
open XuGap.MagneticSpin947 (Spin)
open AddChar

def squareWeight (m d : ZMod n) (i j : Bool) (s : Box4 n) :=
  localWeight m i s.1.1 s.1.2 * localWeight d j s.2.1 s.2.2

theorem square_le (m d : ZMod n) (i j : Bool) (s : Box4 n) :
    ‖squareWeight m d i j s‖ ≤ 1 := by
  rw [squareWeight,norm_mul]
  exact mul_le_one₀ (local_bound _ _ _ _) (norm_nonneg _) (local_bound _ _ _ _)

theorem square_ge (m d : ZMod n) (s : Box4 n) :
    1/4 ≤ ∑ i, ∑ j, ‖squareWeight m d i j s‖^2 := by
  have a := local_floor m s.1.1 s.1.2
  have b := local_floor d s.2.1 s.2.2
  simp only [Fintype.sum_bool,squareWeight,norm_mul,mul_pow]
  linarith only [mul_le_mul a b (by norm_num) (by positivity)]

def unitOffset (n : ℕ) [NeZero n] : Fin 4 → Box4 n :=
  ![((1,0),(0,0)),((0,1),(0,0)),((0,0),(1,0)),((0,0),(0,1))]

def plainStep (n : ℕ) [NeZero n] (i : Fin 4) : UnitaryStep (Layer n) :=
  unweighted (Equiv.addRight (unitOffset n i))

theorem allow_row (a : ZMod n) (i : Bool) (x y : ZMod n) (r : ℂ)
    (ha : ‖ZMod.stdAddChar a - 1‖ ≤ 16*(n:ℝ)⁻¹)
    (hr : ‖r-1‖ ≤ 16*(n:ℝ)⁻¹) :
    ‖localWeight a i x y * r - localWeight a i x (y+1)‖ ≤ 64*(n:ℝ)⁻¹ := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (localWeight a i x y) _).trans ?_
  rw [←mul_sub_one,norm_mul]
  have t := (mul_le_of_le_one_left (norm_nonneg (r-1)) (local_bound a i x y)).trans hr
  have e := (local_across a i x y).trans ha
  linarith only [t,e,show (0:ℝ)≤(n:ℝ)⁻¹ by positivity]

theorem compare_x (m d : ZMod n) (i j : Bool) :
    movePrice (weigh (squareWeight m d i j)) (firstEdge m) (plainStep n 0) (64*(n:ℝ)⁻¹) := by
  apply weigh_price (Equiv.addRight ((1,0),(0,0))) _ (fun u : Box4 n => phaseEdge m u.1.1 u.1.2) (fun _ => stdChar_norm _) (by positivity)
  rintro ⟨⟨x,y⟩,z,t⟩
  simp only [squareWeight,Equiv.coe_addRight,Prod.fst_add,Prod.snd_add,add_zero]
  rw [mul_right_comm,←sub_mul,norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (local_bound d j z t)).trans
    ((local_along m i x y).trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)))

theorem compare_z (m d : ZMod n) (i j : Bool) :
    movePrice (weigh (squareWeight m d i j)) (thirdEdge d) (plainStep n 2) (64*(n:ℝ)⁻¹) := by
  apply weigh_price (Equiv.addRight ((0,0),(1,0))) _ (fun u : Box4 n => phaseEdge d u.2.1 u.2.2) (fun _ => stdChar_norm _) (by positivity)
  rintro ⟨⟨x,y⟩,z,t⟩
  simp only [squareWeight,Equiv.coe_addRight,Prod.fst_add,Prod.snd_add,add_zero]
  rw [mul_assoc,←mul_sub,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (local_bound m i x y)).trans
    ((local_along d j z t).trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)))

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.square_le
#print axioms XuGap.MagneticGrid.square_ge
#print axioms XuGap.MagneticGrid.allow_row
#print axioms XuGap.MagneticGrid.compare_x
#print axioms XuGap.MagneticGrid.compare_z
