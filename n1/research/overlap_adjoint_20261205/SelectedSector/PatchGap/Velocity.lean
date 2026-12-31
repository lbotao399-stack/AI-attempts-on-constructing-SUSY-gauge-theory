import PatchGap.Nearest
import PatchGap.Linearize
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! The right-trivialized tangent of the normalized connector average has one squared radius in the denominator. The derivative of the radius disappears after color projection. -/
namespace XuGap.PatchGap
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 PhysicalWindows
open scoped Matrix.Norms.Operator
open NormedSpace
variable {n : ℕ}

open Filter Topology
open scoped ContDiff
open ActualU1GaugeAdmissionU01
variable {S : Type} [Fintype S]

def velocity (M X : Mat2) (c : Fin 3) := coord c (X * star M) / squared M

theorem velocity_flat (X : Mat2) (c : Fin 3) : velocity 1 X c = coord c X := by
  rw [velocity,star_one,mul_one,squared_one,div_one]

theorem scaled_velocity {M : Mat2} (X : Mat2) (c : Fin 3) (h : 0 < squared M) (u : ℝ) :
    coord c (((normRadius M)⁻¹ • X + u • M) * star (normalize M)) = velocity M X c := by
  rw [normalize,star_smul,star_trivial,add_mul,smul_mul_assoc,smul_mul_assoc,
    mul_smul_comm,mul_smul_comm,map_add,map_smul,map_smul,map_smul,map_smul,coord_real]
  simp only [smul_eq_mul,mul_zero,add_zero,velocity,← radius_sq h,div_eq_mul_inv,
    pow_two]
  ring

theorem normalized_deriv {f : ℝ → Mat2} {X : Mat2} (d : HasDerivAt f X 0)
    (h : 0 < squared (f 0)) :
    ∃ Y : Mat2, HasDerivAt (fun t => normalize (f t)) Y 0 ∧
      ∀ c, coord c (Y * star (normalize (f 0))) = velocity (f 0) X c := by
  have b : HasDerivAt (fun t => squared (f t))
      (scalar (X * star (f 0) + f 0 * star X)) 0 :=
    scalar.hasFDerivAt.comp_hasDerivAt _ (d.fun_mul (star_line d))
  have k := ((b.sqrt h.ne').fun_inv (radius_pos h).ne').fun_smul d
  exact ⟨_,k,fun c => scaled_velocity X c h _⟩

theorem smooth_squared : ContDiff ℝ ω squared :=
  scalar.contDiff.comp (contDiff_id.mul adj.contDiff)

theorem positive_near : ∀ᶠ M in 𝓝 (1 : Mat2), 0 < squared M :=
  smooth_squared.continuous.continuousAt.eventually (lt_mem_nhds (by rw [squared_one]; norm_num))

end
end XuGap.PatchGap
#print axioms XuGap.PatchGap.velocity
#print axioms XuGap.PatchGap.velocity_flat
#print axioms XuGap.PatchGap.scaled_velocity
#print axioms XuGap.PatchGap.normalized_deriv
#print axioms XuGap.PatchGap.smooth_squared
#print axioms XuGap.PatchGap.positive_near
