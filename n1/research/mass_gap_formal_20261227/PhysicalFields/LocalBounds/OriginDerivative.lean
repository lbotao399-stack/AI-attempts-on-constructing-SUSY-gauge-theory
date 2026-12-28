import LocalBounds.OriginRead
/-! Obtain the norm derivative of a compressed translation orbit by testing
against the derivative of the same smooth compact function. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap ContDiff ENat
namespace XuGap
open Compose UniformGradient
open Continuum
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {e : ℝ}
    {g : Generators m} {Λ : Type*} {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {F : PointFamily m Λ} {q : Charges g F.grade} {ℓ : Fin 4 → Λ}
    {z : UniformGradient.Z} {w : Momentum} {v : ℂ}
    {M : PointMultiplet q.physical V τ} {R : SU2 →* (V ≃ₗ[ℂ] V)}
    {encode : Hook.S → τ} {read : ℝ → V →ₗ[ℂ] Op H}
local notation "OpH" => H →L[ℂ] H


variable {φ : Fields m hookTests Λ}
    {A B : hookTests.compact → Module.End ℂ D} {X Y : H →L[ℂ] H}

def Compose.testDerivative (i : Fin 4) (f : hookTests.compact) : hookTests.compact :=
  ⟨hookTests.D i f,hookTests.deriv_mem i f.property⟩

theorem Compose.orbit_parts (g : Generators m) (he : 0 < e) (i : Fin 4)
    (W : ℝ → Op H) (f : hookTests.compact) :
    orbitAverage m e f (g.partialBlock i W e) =
      -orbitAverage m e (testDerivative i f) (W e) := by
  have hd (x : Spacetime) :
      HasLineDerivAt ℝ (hookTests.val f) (hookTests.val (testDerivative i f) x) x (basis i) := by
    change HasLineDerivAt ℝ (hookTests.val f) (hookTests.val (hookTests.D i f) x) x (basis i)
    rw [hookTests.deriv]
    exact ((hookTests.smooth f).differentiable (by simp) x).hasFDerivAt.hasLineDerivAt _
  exact integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (B := ContinuousLinearMap.lsmul ℝ ℝ)
    (orbit_integrable m e (testDerivative i f) (W e))
    (orbit_integrable m e f (g.partialBlock i W e))
    (orbit_integrable m e f (W e)) hd (g.direction i W he)

theorem Compose.entry_derivative (g : Generators m) {he : 0 < e}
    {W : ℝ → Op H} (h : testEntry m he A (W e))
    (i : Fin 4) (hd : ∀ f : hookTests.compact, B f = -A (testDerivative i f)) :
    testEntry m he B (g.partialBlock i W e) := by
  intro f u v
  rw [orbit_parts g he,ContinuousLinearMap.neg_apply,inner_neg_right,h _ u v,
    hd,LinearMap.neg_apply,inner_neg_right]

theorem Compose.entry_direction (h : physicalSmears φ M encode)
    (he : 0 < e) (i : Fin 4) (x : V)
    (hd : ∀ f ∈ Hook.compactTests,
      D1.tested M (encode f) (D1.partialField M i x) = -D1.tested M (encode (Hook.D i f)) x) :
    HasLineDerivAt ℝ ((m.tr e).orbit (readFromTests h e x))
      (readFromTests h e (D1.cart (fun u => D1.d M u x) i)) 0 (D1.axis i) := by
  let W : ℝ → Op H := fun r => readFromTests h r x
  have step := g.direction i W he 0
  rw [(m.tr e).origin] at step
  have eq : readFromTests h e (D1.partialField M i x) = g.partialBlock i W e :=
    entry_unique (read_entry h he _) (entry_derivative (W:=W) g (read_entry h he x) i
      (fun f => hd f f.property))
  have ha : D1.axis i = basis i := by
    funext j
    simp [D1.axis,basis,Pi.single_apply,eq_comm]
  rw [← D1.partial_apply,eq,ha]
  exact step

#print axioms XuGap.Compose.orbit_parts
#print axioms XuGap.Compose.entry_derivative
#print axioms XuGap.Compose.entry_direction
end XuGap
