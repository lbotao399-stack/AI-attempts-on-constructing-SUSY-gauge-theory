import Su2Iteration.Remainder

/-! The original axial Jacobian and breaking insertion in the presence of arbitrary retained marks. Integrating the last field at unit test recovers the microscopic relation. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Block
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

variable {n l : ℕ}

variable (r : FixedRegulator) (j : ℕ) (V : r.gaugeConfig) (m : ℝ)
  (P : SourcePolynomial (refined r j)) {μ : ℝ} (h : finiteTest (refined r j) μ P)
  (A : Marks r) (p : Bra r.slots)

def transformed (c : ℂ) (U : Config (period r j)) :=
  Complex.exp (-(c * (indexValue (refined r j) U:ℂ))) *
    changeReading (refined r j) m (transported r j A p * P) c U

theorem marked_change (c : ℂ) :
    Bounded (period r j) (transformed r j m P A p c) ∧
    onFiber r j V (transformed r j m P A p c) =
      (inserted A j (microscopic (refined r j) m P h)).read V p := by
  have he : transformed r j m P A p c =
      testDensity (refined r j) m (transported r j A p * P) := by
    funext U
    rw [transformed,change_equality,jacobianReading,Complex.exp_neg,mul_left_comm,
      inv_mul_cancel₀ (Complex.exp_ne_zero _),mul_one]
  rw [he,marked_physical]
  exact ⟨((regular_transport r j A p).mul (representative h)).read m,rfl⟩

include h

theorem marked_ward :
    onFiber r j V (testDensity (refined r j) m
      (fun U => variation (axialQ U) (transmit A j U p) * P U)) +
    onFiber r j V (testDensity (refined r j) m
      (fun U => transmit A j U p * variation (axialQ U) (P U))) +
    onFiber r j V (massReading (refined r j) m (transported r j A p * P)) =
    onFiber r j V (indexReading (refined r j) m (transported r j A p * P)) :=
  conditional_ward r j V m _ _ (regular_transport r j A p) (representative h)

theorem final_unit :
    onFiber r j V (testDensity (refined r j) m (fun U => variation (axialQ U) (P U))) +
    onFiber r j V (massReading (refined r j) m P) =
    onFiber r j V (indexReading (refined r j) m P) := by
  have g : Regular (refined r j) P := representative h
  rw [← fiber_add r j V (g.vary.read m) (g.mass m)]
  exact congrArg (onFiber r j V) (funext (ward_equality _ _ P))

theorem final_ward :
    (∫ V, onFiber r j V (testDensity (refined r j) m
      (fun U => variation (axialQ U) (P U))) ∂linkMeasure r.geometry.n) +
    (∫ V, onFiber r j V (massReading (refined r j) m P) ∂linkMeasure r.geometry.n) =
    ∫ U, indexReading (refined r j) m P U ∂linkMeasure (period r j) := by
  have g : Regular (refined r j) P := representative h
  have he {f : Config (period r j) → ℂ} (hf : Bounded (period r j) f) :
      (∫ V, onFiber r j V f ∂linkMeasure r.geometry.n) = ∫ U, f U ∂linkMeasure (period r j) := by
    rw [← nested_integral (r:=r) (j:=j) hf]
    exact integral_congr_ae (Eventually.of_forall fun V => ((history r j).slice hf V).symm)
  rw [he (g.vary.read m),he (g.mass m),
    ← integral_add (g.vary.read m).integrable (g.mass m).integrable]
  exact integral_congr_ae (Eventually.of_forall (ward_equality _ _ P))

end XuGap.Su2Construction.Block
end
