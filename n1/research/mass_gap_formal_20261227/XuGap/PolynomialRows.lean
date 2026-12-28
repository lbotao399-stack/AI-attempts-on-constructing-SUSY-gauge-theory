import XuGap.KernelUniqueness
import XuGap.RadialBasis
import XuGap.SlotTable

/-!
# A Wilson table built from ordinary angular monomials with field-valued coefficients
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

attribute [local instance] sphere_compact

attribute [local instance] angularHilbert_finite
variable {d m : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]

structure PolynomialRows (V : Type) [AddCommGroup V] [Module ℂ V] (d m : ℕ) where
  n : ℕ
  c : Fin n → ℝ → ℂ
  coeff : Fin n → AngleIndex d → SlotPairing m V
  independent : RadialBasis c

variable (T : PolynomialRows V d m)

def PolynomialRows.table : SlotTable (AngularHilbert d) V m where
  n := T.n
  c := T.c
  op j := angularPolynomial (T.coeff j)

def PolynomialRows.series (t : ℝ) (ω : UnitSphere₃) (x y : SlotSpace m) :=
  ∑ j, T.c j t • ((∑ a, indexedMonomial d a ω • T.coeff j a) x y)

theorem PolynomialRows.series_eq (t : ℝ) (ω : UnitSphere₃) (x y : SlotSpace m) :
    T.series t ω x y = ∑ j, T.c j t • T.table.op j (sphereInput d ω) x y := by
  unfold series
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show T.table.op j (sphereInput d ω) = _ from angularPolynomial_read (T.coeff j) ω]

theorem PolynomialRows.observation (L : V →ₗ[ℂ] SlotSpace m) (v w : V)
    (ω : UnitSphere₃) (t : ℝ) :
    (T.table.extend L).value v w (sphereInput d ω) t = T.series t ω (L v) (L w) := by
  rw [T.series_eq]
  rfl

def PolynomialRows.respects (S : Momentum ≃ₗᵢ[ℝ] Momentum) (D : Module.End ℂ V)
    (K : Module.End ℂ (SlotSpace m)) : Prop :=
  ∀ ω i k, ∀ᶠ t in atTop,
    D (T.series t ω (slotUnit i) (slotUnit k)) =
      T.series t (sphereTurn S ω) (K (slotUnit i)) (K (slotUnit k))

#print axioms XuGap.PolynomialRows.series_eq
#print axioms XuGap.PolynomialRows.observation

end XuGap
