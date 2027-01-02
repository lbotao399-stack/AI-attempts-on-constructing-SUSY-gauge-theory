import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic
namespace Step17Source.Occupied.Marked
open scoped Matrix
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1000000
theorem actualNativeWaveExpSubOne432(z:ℂ)(hz:‖z‖≤1):‖Complex.exp z-1‖≤2*‖z‖:=by
  rw [show Complex.exp z-1=(Complex.exp z-1-z)+z by ring]
  exact (norm_add_le _ _).trans (by nlinarith [Complex.norm_exp_sub_one_sub_id_le hz,norm_nonneg z])
theorem actualNativeWaveHalfPowSubOne432(z:ℂ)(hz:‖z‖≤1)(k:ℕ)(hk:k≤2):‖Complex.exp (z/2)^k-1‖≤2*‖z‖:=by
  have h:‖z/2‖=‖z‖/2:=by rw [norm_div];norm_num
  interval_cases k
  · simp
  · rw [pow_one]
    exact (actualNativeWaveExpSubOne432 (z/2) (by rw [h];linarith)).trans (by rw [h];nlinarith [norm_nonneg z])
  · rw [pow_two,←Complex.exp_add,show z/2+z/2=z by ring]
    exact actualNativeWaveExpSubOne432 z hz

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualNativeWaveHalfPowSubOne432
