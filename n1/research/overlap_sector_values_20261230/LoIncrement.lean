import LoGermClaim

/-!
# An exact decomposition of the complex increment into real remainders
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory LorentzGerm
namespace LorentzFirst
variable {T : Theory}

theorem coordinates (z : ℂ) (x : T.H) :
    z • x = z.re • x + z.im • (Complex.I • x) := by
  rw [← Complex.coe_smul,← Complex.coe_smul,smul_smul,← add_smul,Complex.re_add_im]

theorem increment (A B : T.H ≃ₗᵢ[ℂ] T.H) (x y q : T.H) (z : ℂ) :
    A (B y) - A x - z • A q =
      A (B (y-x-z.re • q) + (B x - x - z.im • (Complex.I • q)) + z.re • (B q - q)) := by
  rw [← map_smul,← map_sub,← map_sub]
  apply congrArg A
  rw [map_sub,map_sub,← Complex.coe_smul,map_smul,Complex.coe_smul,
    coordinates (T := T) z q,smul_sub]
  abel

theorem estimate (A B : T.H ≃ₗᵢ[ℂ] T.H) (x y q : T.H) (z : ℂ) {ε : ℝ} (p : 0 < ε)
    (a : ‖y-x-z.re • q‖ ≤ ε/3 * ‖z.re‖)
    (b : ‖B x - x - z.im • (Complex.I • q)‖ ≤ ε/3 * ‖z.im‖)
    (c : ‖B q - q‖ ≤ ε/3) :
    ‖A (B y) - A x - z • A q‖ ≤ ε * ‖z‖ := by
  rw [increment (T := T),A.norm_map]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add_right (norm_add_le _ _) _).trans ?_
  rw [B.norm_map,norm_smul]
  have r : ‖z.re‖ ≤ ‖z‖ := by rw [Real.norm_eq_abs];exact Complex.abs_re_le_norm z
  have i : ‖z.im‖ ≤ ‖z‖ := by rw [Real.norm_eq_abs];exact Complex.abs_im_le_norm z
  have k := mul_le_mul_of_nonneg_left c (norm_nonneg z.re)
  nlinarith

#print axioms LorentzFirst.coordinates
#print axioms LorentzFirst.increment
#print axioms LorentzFirst.estimate
end LorentzFirst
