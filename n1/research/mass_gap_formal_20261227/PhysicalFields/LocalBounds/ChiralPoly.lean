import LocalBounds.PolyDerivative
import LocalBounds.PolarCharge

/-!
The two chiral descendants of an even word belong to the odd
polynomial space of that same region, by real variations only.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap ContDiff ENat
namespace XuGap
open Compose
open Continuum
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 155000
set_option maxRecDepth 4500

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {e : ℝ}
    {g : Generators m} {S Λ : Type*} [AddCommGroup S] [Module ℝ S] {t : Tests S}
    {F : PointFamily m Λ} {w : Momentum} {r : ℝ}
    {n : ℕ} {M : ℝ} {W : ℕ → Ops D}
local notation "OpH" => H →L[ℂ] H

variable (g : Generators m) (pos : ∀ u : D, 0 ≤ (⟪u,s.energy u⟫_ℂ).re)

variable {O O' : Set Spacetime} {p p' : Bool} {A B : Ops D}

variable {q : Charges g F.grade} {a : Λ}


open Displace.Terms UniformGradient

def Compose.derivativeInCharge {R : Type*} [Ring R] [Algebra ℂ R] (A : R) : R →ₗ[ℂ] R :=
  (LinearMap.mul ℂ R).flip A - LinearMap.mul ℂ R A

theorem Compose.poly_chiral (h : rawVariations F q) (z : Z) (ha : LinePoly F g pos O false A) :
    LinePoly F g pos O true (rayOp q z * A - A * rayOp q z) ∧
    LinePoly F g pos O true ((rayOp q z).dagger * A - A * (rayOp q z).dagger) := by
  let L := derivativeInCharge A
  have hi (x y : ℂ) : LinePoly F g pos O true (L (q.realOp x y)) := by
    have t := poly_derivative g pos h x y ha
    rw [show sign false = 1 by rfl,one_smul] at t
    exact t
  change LinePoly F g pos O true (L (rayOp q z)) ∧
    LinePoly F g pos O true (L (rayOp q z).dagger)
  constructor
  · rw [(charge_polarization q z).1,map_add,map_smul,map_smul]
    exact .add (.scale _ (hi _ _)) (.scale _ (hi _ _))
  · rw [(charge_polarization q z).2,map_add,map_smul,map_smul]
    exact .add (.scale _ (hi _ _)) (.scale _ (hi _ _))

theorem Compose.chiral_sequence (h : rawVariations F q) (z : Z)
    (hw : ∀ i, LinePoly F g pos O false (W i)) :
    (∀ i, LinePoly F g pos O true (wordBracket (rayOp q z) W i)) ∧
    (∀ i, LinePoly F g pos O true (wordBracket (rayOp q z).dagger W i)) :=
  ⟨fun i => (poly_chiral g pos h z (hw i)).1,fun i => (poly_chiral g pos h z (hw i)).2⟩

#print axioms XuGap.Compose.poly_chiral
#print axioms XuGap.Compose.chiral_sequence
end XuGap
