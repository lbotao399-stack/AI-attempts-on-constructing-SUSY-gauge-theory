import TargetReconstruction.TargetCutoffs.Algebra
import TargetReconstruction.Statements.OneInputs

/-! Linearity in one raw field, with both contributions of a wrapped test. -/

namespace TargetLabelMotion
open Matrix Complex TargetReconstruction Paper
open scoped ComplexConjugate
noncomputable section
open Filter
open scoped Topology SchwartzMap

variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}
  {X : RawArray p N Z} {c : SU2 → ℝ} {β : ℕ → ℕ → ℝ}

private theorem central : RightAngle (-1) (-1) := by
  have e : (-1 : SL2).val ∈ unitaryGroup (Fin 2) ℂ := by simp [mem_unitaryGroup_iff]
  refine ⟨e, e, 1, fun y => by simp, ?_⟩
  intro i j
  by_cases h : i = j <;> simp [Matrix.one_apply,h]

def observable (X : RawArray p N Z) (m n : ℕ) (f : Test) : X.R →ₗ[ℂ] Observables (N m n) where
  toFun r := ⟨fun U => ∑ x : Lattice (N m n), ((p m / N m n : ℝ) : ℂ)^4 •
    (wrapped (p m) true f (position (p m / N m n) x) • X.Φ m n r x U +
     wrapped (p m) false f (position (p m / N m n) x) • X.Φ m n (X.turn (-1,-1) • r) x U), by
       have h : ∀ (z : ℂ) v x, Tame fun U => z • X.Φ m n v x U :=
         fun z v x => Tame.map (X.tame m n v x) (z • LinearMap.id)
       exact Tame.sum _ fun x => Tame.map (Tame.add (h _ r x) (h _ _ x))
         ((((p m / N m n : ℝ) : ℂ)^4) • LinearMap.id)⟩
  map_add' r s := by
    apply Subtype.ext
    funext U
    simp only [Subalgebra.coe_add, Pi.add_apply, map_add, smul_add, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by rw [add_add_add_comm]
  map_smul' z r := by
    apply Subtype.ext
    funext U
    simp only [Subalgebra.coe_smul, Pi.smul_apply, map_smul, X.semilinear,
      X.turn_linear _ _ central, RingHom.id_apply, show (1 : ℂ ≃+* ℂ) z = z from rfl, Finset.smul_sum]
    refine Finset.sum_congr rfl fun _ _ => ?_
    rw [smul_comm _ z, smul_comm _ z, ← smul_add, smul_comm _ z]

def product (X : RawArray p N Z) (m n : ℕ) (w : Word X.R) : Observables (N m n) :=
  (w.map fun e => observable X m n e.2 e.1).prod

theorem product_eq (X : RawArray p N Z) (m n : ℕ)
    (E : Observables (N m n) →ₗ[ℂ] ℂ)
    (he : ∀ O, E O = expectation (β m n) c O.1) (w : Word X.R) :
    X.value c β m n w = E (product X m n w) := by
  rw [he, RawArray.value, product]
  congr 1
  funext U
  induction w with
  | nil => rfl
  | cons e w ih => simp only [List.map_cons, List.prod_cons, ih]; rfl

end
end TargetLabelMotion

#print axioms TargetLabelMotion.observable
#print axioms TargetLabelMotion.product
#print axioms TargetLabelMotion.product_eq
