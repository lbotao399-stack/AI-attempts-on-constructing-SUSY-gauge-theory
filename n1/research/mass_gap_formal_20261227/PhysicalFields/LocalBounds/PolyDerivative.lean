import LocalBounds.GradeLine

/-!
The real superderivation of an arbitrary polynomial stays in the
same region. Parity flips, with the Leibniz sign on the second term.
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


def Compose.superDerivative {R : Type*} [Ring R] [Algebra ℂ R] (Q : R) (p : Bool) : R →ₗ[ℂ] R :=
  LinearMap.mul ℂ R Q - sign p • (LinearMap.mul ℂ R).flip Q

theorem Compose.line_leibniz {R : Type*} [Ring R] [Algebra ℂ R] (Q A B : R) (p r : Bool) :
    superDerivative Q (xor p r) (A*B) =
      superDerivative Q p A * B + sign p • (A * superDerivative Q r B) := by
  change Q*(A*B) - sign (xor p r) • (A*B*Q) =
      (Q*A - sign p • (A*Q))*B + sign p • (A*(Q*B - sign r • (B*Q)))
  have e : sign (xor p r) = sign p * sign r := by cases p <;> cases r <;> simp [sign]
  rw [e,sub_mul,smul_mul_assoc,mul_sub,mul_smul_comm,smul_sub,smul_smul]
  simp only [mul_assoc]
  abel

theorem Compose.poly_derivative (h : rawVariations F q) (z w : ℂ)
    (ha : LinePoly F g pos O p A) :
    LinePoly F g pos O (!p) (q.realOp z w * A - sign p • (A * q.realOp z w)) := by
  change LinePoly F g pos O (!p) (superDerivative (q.realOp z w) p A)
  induction ha with
  | read a x f hi => exact line_super_derivative g pos h a z w x f hi
  | zero p =>
    rw [map_zero]
    exact .zero _
  | @add p A B _ _ ia ib =>
    rw [map_add]
    exact .add ia ib
  | @scale c p A _ ia =>
    rw [map_smul]
    exact .scale c ia
  | @prod p r A B ha hb ia ib =>
    rw [line_leibniz]
    have h₁ := LinePoly.prod ia hb
    have h₂ := LinePoly.prod ha ib
    rw [show xor (!p) r = !(xor p r) by cases p <;> cases r <;> rfl] at h₁
    rw [show xor p (!r) = !(xor p r) by cases p <;> cases r <;> rfl] at h₂
    exact .add h₁ (.scale _ h₂)

#print axioms XuGap.Compose.line_leibniz
#print axioms XuGap.Compose.poly_derivative
end XuGap
