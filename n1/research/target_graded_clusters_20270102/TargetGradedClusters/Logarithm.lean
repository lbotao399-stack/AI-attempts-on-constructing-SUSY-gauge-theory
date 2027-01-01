import TargetGradedClusters.Powers

/-! The finite logarithm of a normalized series. The Euler equation retains the exact last term before nilpotence. -/

namespace TargetGradedClusters
noncomputable section
open Finset
variable {J : Type*} [LinearOrder J]
variable (p : J → Bool)
def series (F : Table J) : ℕ → Table J
  | 0 => 0
  | n+1 => series F n + ((-1:ℂ)^n / ((n : ℂ)+1)) • power p (F - unitTable) (n+1)

def connected [Fintype J] (F : Table J) := series p F (Fintype.card J)

theorem step (F : Table J) (h : Pure p F) (n : ℕ) :
    deg (series p F (n+1)) = deg (series p F n) +
    ((-1:ℂ)^n) • conv p (power p (F - unitTable) n) (deg F) := by
  rw [series,deg_add,deg_smul,deg_power p (pure_center p h),clean,smul_smul,
    div_mul_cancel₀ _ (show (n:ℂ) + 1 ≠ 0 by norm_cast)]

theorem shift (F H : Table J) (n : ℕ) :
    conv p F (conv p (power p (F - unitTable) n) H) =
      conv p (power p (F - unitTable) n) H +
      conv p (power p (F - unitTable) (n+1)) H := by
  rw [power,← conv_assoc,sub_conv p F unitTable,unit_conv,sub_conv]
  abel

theorem euler_partial {F : Table J} (h : Pure p F) (n : ℕ) :
    conv p F (deg (series p F n)) =
    deg F - ((-1:ℂ)^n) • conv p (power p (F - unitTable) n) (deg F) := by
  induction n with
  | zero =>
    simp [series,power,unit_conv]
    funext s
    simp [conv,deg]
  | succ n ih =>
    rw [step p F h,conv_add,conv_smul,shift,ih,pow_succ,smul_add]
    module

end
end TargetGradedClusters

#print axioms TargetGradedClusters.series
#print axioms TargetGradedClusters.connected
#print axioms TargetGradedClusters.step
#print axioms TargetGradedClusters.shift
#print axioms TargetGradedClusters.euler_partial
