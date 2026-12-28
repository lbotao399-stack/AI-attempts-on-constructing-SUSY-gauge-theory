import TwistStep

/-!
# The three twists in the real adjoint frame
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1400000
set_option maxRecDepth 5000

open Finset
open XuGap.ActualFiniteSU2OverlapU01 (Config Site coord advance SU2 fundamental colorBasis)
open XuGap.MagneticSpin947 (Spin)
open XuGap.NativeFourierGradient947 (coordinateStep)
open XuGap.ActualMagneticSignedPaths (opposite)
variable {n : ℕ} [NeZero n]

def crossSign (j : Fin 3) (i : Fin 4) : ℂ :=
  if (i=0 ∧ j≠0) ∨ (i=1 ∧ j≠1) then -1 else 1

def seamValue (j : Fin 3) (i : Fin 4) (x : FlatSite n) : ℂ :=
  if (x i).val+1=n then crossSign j i else 1

def sheet (j : Fin 3) (y : FlatSite (2*n)) : ℂ :=
  (if j=0 then 1 else sheetSign (y 0)) * (if j=1 then 1 else sheetSign (y 1))

omit [NeZero n] in
theorem sheet_unit (j : Fin 3) (y : FlatSite (2*n)) : ‖sheet j y‖=1 := by
  unfold sheet
  split_ifs <;> simp [norm_mul,sheet_norm]

omit [NeZero n] in
theorem seam_unit (j : Fin 3) (i : Fin 4) (y : FlatSite n) : ‖seamValue j i y‖=1 := by
  unfold seamValue crossSign
  split_ifs <;> simp

theorem cell_step (y : FlatSite (2*n)) (i : Fin 4) :
    (coverCell n (y+coordinateStep i)).1 = (coverCell n y).1 + coordinateStep i := by
  funext k
  change baseCell (y k+_) = baseCell (y k)+_
  by_cases h : k=i <;> simp [coordinateStep,h,base_succ]

theorem sheet_step (y : FlatSite (2*n)) (j : Fin 3) (i : Fin 4) :
    sheet j (y+coordinateStep i) = sheet j y * seamValue j i (coverCell n y).1 := by
  change _ = _ * if (baseCell (y i)).val+1=n then crossSign j i else 1
  fin_cases i <;> fin_cases j <;>
    simp [sheet,coordinateStep,sheet_succ,crossSign,mul_comm,mul_left_comm,mul_assoc]

def halfMove (n : ℕ) (j : Fin 3) : FlatSite (2*n) :=
  fun i => if i = (if j=0 then 1 else 0) then (n:ZMod (2*n)) else 0

theorem cover_half (y : FlatSite (2*n)) (j : Fin 3) :
    (coverCell n (y+halfMove n j)).1 = (coverCell n y).1 := by
  funext k
  change baseCell (y k+halfMove n j k) = baseCell (y k)
  unfold halfMove
  by_cases e : k = (if j=0 then 1 else 0)
  · rw [if_pos e,half_base]
  rw [if_neg e,add_zero]

theorem sheet_half (y : FlatSite (2*n)) (j : Fin 3) :
    sheet j (y+halfMove n j) = -sheet j y := by
  fin_cases j <;> simp [sheet,halfMove,half_sign]

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.sheet_unit
#print axioms XuGap.MagneticGrid.seam_unit
#print axioms XuGap.MagneticGrid.cell_step
#print axioms XuGap.MagneticGrid.sheet_step
#print axioms XuGap.MagneticGrid.cover_half
#print axioms XuGap.MagneticGrid.sheet_half
