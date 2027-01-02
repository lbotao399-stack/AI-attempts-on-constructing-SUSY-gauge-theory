import Su2Iteration.Divergence

/-! The weak current is expressed using two readings of the same image and the unreduced microscopic overlap insertion. The third summand is integrable separately. -/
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

open CliffordAlgebra

variable (r : FixedRegulator) (j : ℕ) (V : r.gaugeConfig) (m : ℝ)
  (P : SourcePolynomial (refined r j))

def remainderRow (u : Test r.slots) (p : Bra r.slots) : SourcePolynomial (refined r j) :=
  fun U => gen (u ᵥ* (chir * dilation r j U * overlap U)) * chain r j U p

def lastTest (p : Bra r.slots) : SourcePolynomial (refined r j) := fun U => chain r j U p * P U

theorem lastTest_read {μ : ℝ} (h : finiteTest (refined r j) μ P) (p : Bra r.slots) :
    (iterateBlock r j (microscopic (refined r j) m P h)).read V p =
      onFiber r j V (testDensity (refined r j) m (lastTest r j P p)) := by
  rw [iterated_fiber]
  simp only [microscopic_read,onFiber,testDensity,lastTest,chain_pull]

theorem fiber_minus {f g : Config (period r j) → ℂ} (hf : Bounded (period r j) f)
    (hg : Bounded (period r j) g) :
    onFiber r j V (fun U => f U - g U) = onFiber r j V f - onFiber r j V g :=
  MeasureTheory.integral_sub (fiber_exists r j V hf) (fiber_exists r j V hg)

theorem current_read {μ : ℝ} (h : finiteTest (refined r j) μ P) (u : Test r.slots)
    (p : Bra r.slots) :
    Bounded (period r j) (testDensity (refined r j) m (remainderRow r j u p * P)) ∧
    current r j V m P u p =
      (iterateBlock r j (microscopic (refined r j) m P h)).read V (gen (u ᵥ* chir) * p) -
      (covariance j:ℂ) * (iterateBlock r j (microscopic (refined r j) m P h)).read V
        (contractLeft (contactForm r.geometry.n (u ᵥ* chir)) p) -
      onFiber r j V (testDensity (refined r j) m (remainderRow r j u p * P)) := by
  let D := testDensity (refined r j) m
  let X := gen (u ᵥ* chir) * p
  let Y := contractLeft (contactForm r.geometry.n (u ᵥ* chir)) p
  have g : Regular (refined r j) P := representative h
  have hx := ((regular_chain r j X).mul g).read m
  have hy := (bounded_continuous (continuous_const (y:=(covariance j:ℂ)))).mul
    (((regular_chain r j Y).mul g).read m)
  have hc := ((regular_current r j u p).mul g).read m
  have he : D (remainderRow r j u p * P) =
      fun U => D (lastTest r j P X) U - (covariance j:ℂ) * D (lastTest r j P Y) U -
        D (currentRow r j u p * P) U := by
    funext U
    simp only [D,lastTest,X,Y,testDensity,Pi.mul_apply,currentRow,current_identity,
      sub_mul,map_sub,smul_mul_assoc,map_smul,smul_eq_mul,remainderRow]
    ring
  rw [show testDensity (refined r j) m = D from rfl,he]
  change Bounded (period r j) (D (lastTest r j P X)) at hx
  change Bounded (period r j) (fun U => (covariance j:ℂ) * D (lastTest r j P Y) U) at hy
  change Bounded (period r j) (D (currentRow r j u p * P)) at hc
  refine ⟨(hx.minus hy).minus hc,?_⟩
  rw [fiber_minus r j V (hx.minus hy) hc,fiber_minus r j V hx hy,
    lastTest_read,lastTest_read]
  have hs : onFiber r j V (fun U => (covariance j:ℂ) * D (lastTest r j P Y) U) =
      (covariance j:ℂ) * onFiber r j V (D (lastTest r j P Y)) :=
    integral_const_mul _ _
  rw [hs]
  exact (sub_sub_cancel _ _).symm

end XuGap.Su2Construction.Block
end
