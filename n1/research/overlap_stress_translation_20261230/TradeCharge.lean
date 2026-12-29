import JacobiError
import StressClaim

/-!
# Trade the localized odd row for the global row inside an outer variation
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix
open GoT GoT.Theory
namespace LocalStress
variable {T : Theory}

/-- The common parameter in both single-field rules is the same cutoff. -/
def Acts (T : Theory) (q : Module.End ℂ T.U.smooth) (δ : Module.End ℂ T.L) (h : Test) :=
  ∀ V, q * T.field V h - T.field (T.par V) h * q = T.field (δ V) h

theorem swap_inside {X Q W : Module.End ℂ T.U.smooth} {δ γ : Module.End ℂ T.L}
    (tw : ∀ V, T.par (T.par V) = V)
    (odd : ∀ V, T.par (γ V) = -γ (T.par V)) {h : Test}
    (loc : Acts T X δ h) (glob : Acts T Q δ h) (opp : Acts T W γ h)
    (V : T.L) :
    (W * X + X * W) * T.field V h - T.field V h * (W * X + X * W) =
    (W * Q + Q * W) * T.field V h - T.field V h * (W * Q + Q * W) := by
  have b (U) : (X-Q) * T.field U h = T.field (T.par U) h * (X-Q) := by
    rw [sub_mul, mul_sub, sub_eq_iff_eq_add.mp (loc U), sub_eq_iff_eq_add.mp (glob U),
      add_sub_add_left_eq_sub]
  have b' := b (T.par V)
  have e := opp (T.par V)
  rw [tw] at b' e
  refine local_error (b V) b' (opp V) e ?_
  rw [b, odd, map_neg, LinearMap.neg_apply]

#print axioms LocalStress.Acts
#print axioms LocalStress.swap_inside
end LocalStress
