import TargetPressureFinite.AverageCore
namespace TargetThinAnnihilator
noncomputable section
open Paper Matrix
variable {n : Type*} [Fintype n] [DecidableEq n]
theorem gauss_sum (B C : Matrix n n ℂ) :
    gaussianOn (B + C) = gaussianOn B * gaussianOn C := by
  change grassExp (form (B+C)) = grassExp (form B) * grassExp (form C)
  rw [form_add, Paper.exp_add (form_even B) (form_even C) (form_body B) (form_body C)]

theorem gauss_swap (Y : Grass n) (B : Matrix n n ℂ) :
    Y * gaussianOn B = gaussianOn B * Y :=
  Subalgebra.mem_center_iff.mp (exp_central (form_even B)) Y
end
end TargetThinAnnihilator
