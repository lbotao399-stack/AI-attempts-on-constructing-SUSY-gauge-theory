import Paper.Smeared

/-! # Center after smearing

The mixed insertion uses the projected weight and one subtraction
inside the Grassmann integral. It can be estimated before division.
No pointwise fermion normalization occurs. -/

namespace Paper
open MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder
attribute [local instance] YM.CF.opCStarAlgebra
noncomputable section

variable {N : ℕ+} {c : SU2 → ℝ} (hc : IsCutoff c) (β : ℝ)
include hc

theorem expectation_sub {X Y : GaugeField (N*2) → Grassmann N}
    (x : Tame X) (y : Tame Y) (z : ℂ) :
    expectation β c (fun U => X U - z • Y U) = expectation β c X - z * expectation β c Y := by
  let G (O : GaugeField (N*2) → Grassmann N) (U : GaugeField (N*2)) :=
    (wilsonWeight β c U : ℂ) * berezin
      (gaussian (onSpin chargeConj * overlap (opposite N) (fermionLinks U)) * O U)
  have i : Integrable (G X) (gaugeMeasure (N*2)) :=
    integrand_integrable (opposite N) (wilsonFamily N β hc) x
  have j : Integrable (G Y) (gaugeMeasure (N*2)) :=
    integrand_integrable (opposite N) (wilsonFamily N β hc) y
  have e : latticeIntegral β c (fun U => X U - z • Y U) =
      ∫ U, G X U - z * G Y U ∂gaugeMeasure (N*2) := by
    refine integral_congr_ae (ae_of_all _ fun U => ?_)
    simp only [G,mul_sub,map_sub,mul_smul_comm,map_smul,smul_eq_mul]
    rw [mul_left_comm _ z]
    rfl
  rw [expectation,e,integral_sub i (j.const_mul z),integral_const_mul,sub_div,mul_div_assoc]
  rfl

theorem centered_weight (R : GaugeField (N*2) → ℝ)
    {O : GaugeField (N*2) → Grassmann N}
    (o : Tame (fun U => (R U : ℂ) • O U))
    (v : Tame (fun U => (R U : ℂ) • (1 : Grassmann N))) (z : ℂ) :
    expectation β c (fun U => (R U : ℂ) • (O U - z • 1)) =
      expectation β c (fun U => (R U : ℂ) • O U) -
      z * expectation β c (fun U => (R U : ℂ) • (1 : Grassmann N)) := by
  rw [← expectation_sub hc β o v z]
  exact congrArg (expectation β c) (funext fun U => by rw [smul_sub,smul_comm _ z])

namespace Readings
open Occupied
/-- The same centering for the target word before and after projection.
The unweighted insertion has exactly zero expectation. -/
theorem centered_fields {t : ℝ} (p : 0 < t) (F : GaugeField (N*2) → ℝ) (g : Continuous F)
    (s : ∀ U ∈ hardSet (N*2) t, 0 < wilsonWeight β c U)
    (a : ℝ) (Z : Matrix Field Field ℂ) {k : ℕ} (l : Fin k → Field)
    (f : (Fin k → Space) → ℂ) :
    let O := smearedFields N a Z l f
    let A := latticeCorrelation (N:=N) a β c Z l f
    let R := fun U => projected β c t F (read U)
    let D := expectation β c (fun U => (R U : ℂ) • (1 : Grassmann N))
    let X := expectation β c (fun U => (R U : ℂ) • O U)
    let W := fun U => O U - A • 1
    expectation β c W = 0 ∧
      expectation β c (fun U => (R U : ℂ) • W U) = X - A * D ∧
      expectation β c (fun U => (relative β c t F U : ℂ) • W U) = X - A * D := by
  intro O A R D X W
  have o : Tame O := (smeared_smooth a Z l f).tame
  have v : Tame (fun _ : GaugeField (N*2) => (1 : Grassmann N)) := tame_const _
  have x := projected_word hc β p F g s o (smeared_read a Z l f)
  have y := projected_word hc β p F g s v (fun _ _ _ => rfl)
  refine ⟨?_,centered_weight hc β R x.1 y.1 A,?_⟩
  · unfold W
    rw [expectation_sub hc β o v A,expectation_one N β hc]
    change expectation β c (smearedFields N a Z l f) - A * 1 = 0
    rw [smeared_expectation a Z l f hc β,mul_one,sub_self]
  · unfold W X D R
    rw [centered_weight hc β _ (relative_tame hc β F g s o)
      (relative_tame hc β F g s v) A,x.2,y.2]

end Readings
end
end Paper
