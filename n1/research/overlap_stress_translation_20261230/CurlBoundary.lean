import StressClaim
import AxialParity
import ProfileMargin

/-!
# The curl improvement commutes with the interior
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix
open GoT GoT.Theory
namespace LocalStress
variable {T : Theory}

theorem repeated_time (ν σ : Fin 4) : lc 0 ν 0 σ = 0 := by
  unfold lc
  apply neg_eq_zero.mpr
  apply Matrix.det_zero_of_row_eq (show (0:Fin 4) ≠ 2 by decide)
  rfl

theorem curl_commutes (s : Seed T) (V : T.L) {h f : Test} {ρ τ r : ℝ}
    (d : InDiamond ρ h) (m : 2 * ρ + τ < r) (uf : ChargeProfile τ r f)
    (ν : Fin 4) :
    T.field (T.C3 0 ν) f * T.field V h = T.field V h * T.field (T.C3 0 ν) f := by
  simp only [Theory.C3, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  by_cases hj : j = 0
  · simp [hj,repeated_time]
  · rw [s.field_der _ _ _ _ (spatialDer_apply j f)]
    simp only [smul_mul_assoc,mul_smul_comm,
      s.local_even (T.R k) V (even_R s k) _ _ (derivative_separated uf d m hj)]

#print axioms LocalStress.repeated_time
#print axioms LocalStress.curl_commutes
end LocalStress
