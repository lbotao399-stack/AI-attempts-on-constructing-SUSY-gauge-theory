import OddSlide
import GoT.Lib.Point

/-!
# Uniform bounds on arbitrary convex combinations of translates
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix
open GoT GoT.Theory LocalStress
namespace OddLocal
variable {T : Theory}

open CurrentBalance GoT.Deriv Set

def mix (f : Test) (A : Set E4) : Set Test :=
  convexHull ℝ ((fun x => tr x f) '' A)

theorem mix_ind {f : Test} {A : Set E4} (P : Test → Prop)
    (p : ∀ x ∈ A, P (tr x f))
    (c : ∀ h k, P h → P k → ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a+b=1 →
      P ((a : ℂ) • h + (b : ℂ) • k)) :
    ∀ h ∈ mix f A, P h := by
  have u : Convex ℝ {h | P h} := by
    intro h hh k hk a b ha hb e
    change P (a • h + b • k)
    simpa only [Complex.coe_smul] using c h k hh hk a b ha hb e
  have i : (fun x => tr x f) '' A ⊆ {h | P h} := by
    rintro _ ⟨x,hx,rfl⟩
    exact p x hx
  exact fun _ hh => convexHull_min i u hh

theorem flat_mix {f : Test} {A : Set E4} {M : Type*} [AddCommGroup M] [Module ℂ M]
    (L : Test →ₗ[ℂ] M) (v : M) (z : ∀ x ∈ A, L (tr x f) = v) :
    ∀ h ∈ mix f A, L h = v := by
  apply mix_ind (fun h => L h = v) z
  intro h k hh hk a b _ _ e
  rw [map_add, map_smul, map_smul, hh, hk, ← add_smul, ← ofReal_add, e, ofReal_one, one_smul]

theorem fixed_translate (d : Data T) (V : T.L) (f : Test) (x : E4) (v : T.U.smooth) :
    T.field V (tr x f) v = T.U.move x (T.field V f (T.U.move (-x) v)) := by
  rw [translate d]
  have e : T.U.move x (T.U.move (-x) v) = v := by
    apply Subtype.ext
    change T.U.trans x (T.U.trans (-x) v) = (v : T.H)
    rw [← T.U.trans_add, add_neg_cancel, Move.trans_zero]
  rw [e]

#print axioms OddLocal.mix
#print axioms OddLocal.mix_ind
#print axioms OddLocal.flat_mix
#print axioms OddLocal.fixed_translate
end OddLocal
