import GoT.Lib.Deriv
import BalanceData

/-!
# Differentiate the field translation identity with three analytic premises

The argument is from GoT.Move.move_field and GoT.Deriv.gen_field, with the
hypotheses restricted to field_trans, field_star and field_bound.
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix
open GoT GoT.Theory LocalStress
namespace CurrentBalance
variable {T : Theory}

open scoped GoT.LineDeriv
open Filter Topology GoT.Deriv

theorem translate (h : Data T) (V : T.L) (g : Test) (x : E4) (v : T.U.smooth) :
    T.U.move x (T.field V g v) = T.field V (g.compSubConstCLM ℂ x) (T.U.move x v) :=
  Subtype.ext (h.field_trans V x g _ (fun y => by simp) v)

theorem reduced_gen (h : Data T) (e : E4) (V : T.L) (f : Test) :
    T.U.gen e * T.field V f - T.field V f * T.U.gen e = -T.field V (∂_{e} f) := by
  refine LinearMap.ext fun v => Move.ext_weak T.U fun w => ?_
  let L : Test →ₗ[ℂ] T.H :=
    T.U.smooth.subtype ∘ₗ (LinearMap.applyₗ w) ∘ₗ T.field (T.star V)
  have hL (g) : L g = (T.field (T.star V) g w : T.H) := rfl
  obtain ⟨N, hN⟩ := h.field_bound (T.star V)
  obtain ⟨C, S, b⟩ := hN 0
  have dA := hasDerivAt_tr L S (C * ‖(T.U.energy (0 + N) w : T.H)‖) (fun g => by
    have := b g w
    rw [show T.U.energy 0 = 1 from pow_zero _] at this
    rw [hL]
    refine this.trans (le_of_eq (by ring))) (Deriv.cj f) e
  have dB := orbit_deriv v e
  have d1 := dA.inner ℂ dB
  have d2 := (hasDerivAt_const (0 : ℝ) (w : T.H)).inner ℂ (orbit_deriv (T.field V f v) e)
  have eq : (fun r : ℝ => ⟪L (tr (r • e) (Deriv.cj f)), T.U.trans (r • e) (v : T.H)⟫_ℂ) =
      fun r : ℝ => ⟪(w : T.H), T.U.trans (r • e) (T.field V f v : T.H)⟫_ℂ := by
    funext r
    have m := congrArg (Subtype.val) (translate h V f (r • e) v)
    change T.U.trans (r • e) (T.field V f v : T.H) = _ at m
    rw [m, h.field_star V _ (tr (r • e) (Deriv.cj f)) (fun x => rfl)]
    rfl
  rw [eq] at d1
  have k := d2.unique d1
  have t0 : T.U.trans ((0 : ℝ) • e) (v : T.H) = v := by rw [zero_smul, Move.trans_zero]
  rw [t0, zero_smul, tr_zero, inner_zero_left,
    add_zero, inner_neg_left, hL, hL, ld_cj, ← h.field_star V f (Deriv.cj f) (Deriv.cj_apply f),
    ← h.field_star V _ (Deriv.cj (∂_{e} f)) (Deriv.cj_apply _)] at k
  simp only [LinearMap.sub_apply, LinearMap.neg_apply, Module.End.mul_apply, Submodule.coe_sub,
    Submodule.coe_neg, inner_sub_right, inner_neg_right]
  rw [k]
  ring

#print axioms CurrentBalance.translate
#print axioms CurrentBalance.reduced_gen
end CurrentBalance
