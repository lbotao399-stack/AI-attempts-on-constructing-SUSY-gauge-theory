import FdEnergyClaim
import GoT.Lib.Deriv

/-!
# Weak differentiation with only the order-zero estimate
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap ENNReal
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorValue
namespace FieldReconstruction
variable {T : Theory}

open scoped GoT.LineDeriv
open GoT.Deriv

/-- The differentiation argument of GoT.Deriv.gen_field, using three local hypotheses. -/
theorem generator : GeneratorClaim := by
  intro T b a m e V f
  refine LinearMap.ext fun v => Move.ext_weak T.U fun w => ?_
  let L : Test →ₗ[ℂ] T.H :=
    T.U.smooth.subtype ∘ₗ (LinearMap.applyₗ w) ∘ₗ T.field (T.star V)
  have hL (g) : L g = (T.field (T.star V) g w : T.H) := rfl
  obtain ⟨N,C,S,k⟩ := b (T.star V)
  have dA := hasDerivAt_tr L S (C * ‖(T.U.energy N w : T.H)‖) (fun g => by
    rw [hL]
    exact (k g w).trans_eq (by ring)) (Deriv.cj f) e
  have d1 := dA.inner ℂ (orbit_deriv v e)
  have d2 := (hasDerivAt_const (0 : ℝ) (w : T.H)).inner ℂ (orbit_deriv (T.field V f v) e)
  have eq : (fun r : ℝ => ⟪L (tr (r • e) (Deriv.cj f)),T.U.trans (r • e) (v : T.H)⟫_ℂ) =
      fun r : ℝ => ⟪(w : T.H),T.U.trans (r • e) (T.field V f v : T.H)⟫_ℂ := by
    funext r
    rw [m V _ _ (tr (r • e) f) (fun x => by simp [tr]),
      a V _ (tr (r • e) (Deriv.cj f)) (fun x => rfl)]
    rfl
  rw [eq] at d1
  have t := d2.unique d1
  have t0 : T.U.trans ((0 : ℝ) • e) (v : T.H) = v := by rw [zero_smul,Move.trans_zero]
  rw [t0,zero_smul,tr_zero,inner_zero_left,add_zero,inner_neg_left,hL,hL,ld_cj,
    ← a V f (Deriv.cj f) (Deriv.cj_apply f),← a V _ (Deriv.cj (∂_{e} f)) (Deriv.cj_apply _)] at t
  simp only [LinearMap.sub_apply,LinearMap.neg_apply,Module.End.mul_apply,Submodule.coe_sub,
    Submodule.coe_neg,inner_sub_right,inner_neg_right]
  rw [t]
  ring

#print axioms FieldReconstruction.generator
end FieldReconstruction
