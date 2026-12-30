import PairObserver.KineticCut

/-! Singular height read from a full matrix projection. -/
noncomputable section
namespace PairObserver
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Matrix
open scoped Matrix.L2OpNorm InnerProductSpace
variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {A P : Matrix ι ι ℂ} {c : ℝ}

omit [DecidableEq ι] in
theorem cast_square (x : vec ι) : (↑(‖x‖^2) : ℂ) = ⟪x,x⟫_ℂ := by
  rw [inner_self_eq_norm_sq_to_K,Complex.ofReal_pow]
  rfl

theorem projected_energy (h : Aᴴ * A * P = ((c^2:ℝ):ℂ) • P) (x : vec ι) :
    ‖act A (act P x)‖^2 = c^2 * ‖act P x‖^2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul,cast_square,cast_square (act P x),
    pull A, ← compose Aᴴ,← compose (Aᴴ*A),h,scaled_action,inner_smul_right]

#print axioms PairObserver.cast_square
#print axioms PairObserver.projected_energy

end PairObserver
end
