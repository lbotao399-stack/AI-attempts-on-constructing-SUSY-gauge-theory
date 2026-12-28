import Admission

/-!
# The original weak threshold and the least auxiliary side
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Filter Topology
variable {x C r : ℝ} {n : ℕ}

def unitGrowth (x : ℝ) := Real.exp ((Real.log (Real.log x))^2)

def targetSide (x : ℝ) := Real.exp (Real.log x/4 - 3*(Real.log (Real.log x))^2/8)

def blockRadius (x : ℝ) : ℕ := ⌈(Real.log x)^2⌉₊

theorem loglog_large : Tendsto (fun x : ℝ => Real.log (Real.log x)) atTop atTop :=
  Real.tendsto_log_atTop.comp Real.tendsto_log_atTop

theorem target_eq (hx : 0 < x) :
    targetSide x = x^((1:ℝ)/4) * (unitGrowth x)^(-(3:ℝ)/8) := by
  rw [targetSide,unitGrowth,Real.rpow_def_of_pos hx,Real.rpow_def_of_pos (Real.exp_pos _),
    Real.log_exp,←Real.exp_add]
  congr 1
  ring

theorem target_positive (x : ℝ) : 0 < targetSide x := Real.exp_pos _

theorem cube_price {t : ℝ} (p : 512 ≤ t) : 6*t^2 ≤ Real.exp t := by
  have h : t/3 ≤ Real.exp (t/3) := by linarith only [Real.add_one_le_exp (t/3)]
  have q : 0 ≤ t/3 := by linarith
  have a : Real.exp (t/3)^3 = Real.exp t := by
    rw [←Real.exp_nat_mul]
    congr 1
    norm_num
    ring
  rw [←a]
  apply le_trans _ (pow_le_pow_left₀ q h 3)
  linarith only [mul_le_mul_of_nonneg_right p (sq_nonneg t),sq_nonneg t]

theorem side_growth (hx : 1 < x) (h : 512 ≤ Real.log (Real.log x)) :
    unitGrowth x ≤ targetSide x := by
  have y := cube_price h
  rw [Real.exp_log (Real.log_pos hx)] at y
  rw [unitGrowth,targetSide,Real.exp_le_exp]
  linarith only [y,sq_nonneg (Real.log (Real.log x))]

theorem weak_identity (hx : 0 < x) :
    (targetSide x)^2 * weak x = Real.exp ((Real.log (Real.log x))^2/4) := by
  have e := Real.exp_half (Real.log x)
  rw [Real.exp_log hx] at e
  rw [weak,←e,targetSide,←Real.exp_nat_mul,←Real.exp_sub,
    ←Real.exp_add]
  congr 1
  norm_num
  ring

theorem weight_identity (hx : 0 < x) :
    (3*targetSide x)^4 * (unitGrowth x/x) =
      81 * Real.exp (-((Real.log (Real.log x))^2)/2) := by
  have e : unitGrowth x/x = Real.exp ((Real.log (Real.log x))^2 - Real.log x) := by
    rw [Real.exp_sub,Real.exp_log hx]; rfl
  rw [mul_pow,targetSide,e,←Real.exp_nat_mul,mul_assoc,←Real.exp_add]
  norm_num
  ring

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.loglog_large
#print axioms XuGap.MagneticGrid.target_eq
#print axioms XuGap.MagneticGrid.target_positive
#print axioms XuGap.MagneticGrid.cube_price
#print axioms XuGap.MagneticGrid.side_growth
#print axioms XuGap.MagneticGrid.weak_identity
#print axioms XuGap.MagneticGrid.weight_identity
