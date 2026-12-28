import XuGap.SlotVariation

/-!
# The infinitesimal undotted Cartan rule follows on the constant component
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

attribute [local instance] sphere_compact

attribute [local instance] angularHilbert_finite
variable {d m : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]

variable {T : PolynomialRows V d m} {S : Momentum ≃ₗᵢ[ℝ] Momentum}
    {D : Module.End ℂ V} {K : Module.End ℂ (SlotSpace m)}

structure TensorCircle (D : Module.End ℂ V) (K : Module.End ℂ (SlotSpace m)) where
  rot : ℝ → Momentum ≃ₗᵢ[ℝ] Momentum
  spin : ℝ → Module.End ℂ V
  slots : ℝ → Module.End ℂ (SlotSpace m)
  start : ∀ x, slots 0 x = x
  output : ∀ v (k : V →ₗ[ℂ] ℂ), HasDerivAt (fun t => k (spin t v)) (Complex.I * k (D v)) 0
  input : ∀ x i, HasDerivAt (fun t => slots t x i) (Complex.I * K x i) 0

variable (U : TensorCircle D K)

def TensorCircle.covariant (T : PolynomialRows V d m) : Prop :=
  ∀ t, T.respects (U.rot t) (U.spin t) (U.slots t)

theorem TensorCircle.constant (h : U.covariant T) (j : Fin T.n) (a b : Fin m) (t : ℝ) :
    U.spin t (T.table.op j (1,0) (slotUnit a) (slotUnit b)) =
      T.table.op j (1,0) (U.slots t (slotUnit a)) (U.slots t (slotUnit b)) := by
  rw [(h t).mode j (1,0),modeLift_apply,map_zero]

theorem TensorCircle.derive (h : U.covariant T) (j : Fin T.n) (a b : Fin m) :
    D (T.table.op j (1,0) (slotUnit a) (slotUnit b)) =
      T.table.op j (1,0) (K (slotUnit a)) (slotUnit b) +
      T.table.op j (1,0) (slotUnit a) (K (slotUnit b)) := by
  apply output_ext
  intro k
  have e := U.output (T.table.op j (1,0) (slotUnit a) (slotUnit b)) k
  simp_rw [U.constant h j a b] at e
  exact mul_left_cancel₀ Complex.I_ne_zero
    (e.unique (T.cartan_variation j k U.start U.input (slotUnit a) (slotUnit b)))

#print axioms XuGap.TensorCircle.constant
#print axioms XuGap.TensorCircle.derive

end XuGap
