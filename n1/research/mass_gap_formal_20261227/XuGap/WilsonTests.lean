import XuGap.ModulusResidual

/-!
# A first-order comparison on smooth test columns

The target w can already include the mesh factor. Only three
residuals of the nearest-neighbour Wilson operator have to be
controlled on the tests. The estimate is also valid when w is zero.
-/

noncomputable section
open Matrix
open scoped Matrix.L2OpNorm
namespace XuGap

variable {S : Type*} [Fintype S] [DecidableEq S] (F : SpinTransport S)
local notation "opS" => (toEuclideanCLM (𝕜 := ℂ) (n := S))

theorem SpinTransport.polar_residual (v : SpinSpace S)
    (h : ∀ {r : ℝ}, r ∈ spectrum ℝ F.kernel → 1/2 ≤ r^2) :
    ‖opS F.polarStep v - opS F.negativeWilson v‖ ≤
      ‖opS (1 - F.kernel * F.kernel) v‖ := by
  rw [F.polar_factor h,map_mul,ContinuousLinearMap.mul_apply,← map_sub,
    spin_unitary_isometry (F.polar_unitary h)]
  simpa only [map_sub,map_one,ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply]
    using absolute_residual F.kernel_star v

theorem SpinTransport.square_residual [Nonempty S] (v w : SpinSpace S) :
    let X := F.negativeWilson
    ‖opS (1 - F.kernel * F.kernel) v‖ ≤
      7*‖opS X v + v - w‖ + ‖opS (star X) v + v + w‖ + ‖opS (star X) w + w‖ := by
  let X := F.negativeWilson
  let a := opS X v + v - w
  let b := opS (star X) v + v + w
  let c := opS (star X) w + w
  have he : opS (1 - F.kernel * F.kernel) v = b - opS (star X) a - c := by
    unfold a b c X
    rw [F.kernel_square,map_sub,map_one,ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.one_apply,map_mul,ContinuousLinearMap.mul_apply,map_sub,map_add]
    abel
  have hh := (opS (star X)).le_opNorm a
  rw [← Matrix.cstar_norm_def,norm_star] at hh
  have hk := hh.trans (mul_le_mul_of_nonneg_right F.wilson_norm (norm_nonneg _))
  rw [he]
  apply (norm_sub_le _ _).trans
  apply add_le_add_right
  exact (norm_sub_le _ _).trans ((add_le_add le_rfl hk).trans_eq (add_comm _ _))

theorem SpinTransport.test_residual [Nonempty S] (v w : SpinSpace S)
    (h : ∀ {r : ℝ}, r ∈ spectrum ℝ F.kernel → 1/2 ≤ r^2) :
    let X := F.negativeWilson
    ‖opS F.halfOverlap v + opS F.halfOverlap v - w‖ ≤
      8*‖opS X v + v - w‖ + ‖opS (star X) v + v + w‖ + ‖opS (star X) w + w‖ := by
  have he : opS F.halfOverlap v + opS F.halfOverlap v - w =
      (opS F.polarStep v - opS F.negativeWilson v) +
      (opS F.negativeWilson v + v - w) := by
    rw [← ContinuousLinearMap.add_apply,← map_add,SpinTransport.halfOverlap,
      show (1/2:ℝ) • (1 + F.polarStep) + (1/2:ℝ) • (1 + F.polarStep) = 1 + F.polarStep by module,
      map_add,map_one,ContinuousLinearMap.add_apply,ContinuousLinearMap.one_apply]
    abel
  rw [he]
  apply (norm_add_le _ _).trans
  dsimp only
  linarith only [(F.polar_residual v h).trans (F.square_residual v w)]

end XuGap

#print axioms XuGap.SpinTransport.polar_residual
#print axioms XuGap.SpinTransport.square_residual
#print axioms XuGap.SpinTransport.test_residual
