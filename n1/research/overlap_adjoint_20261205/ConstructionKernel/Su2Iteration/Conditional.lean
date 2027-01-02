import Su2Iteration.WardBorel

/-! Axial transport through the full fine fiber. The index, mass and each source hit occur inside the original integral. -/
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

variable (r : FixedRegulator) (j : ℕ) (V : r.gaugeConfig)

def onFiber (f : Config (period r j) → ℂ) : ℂ :=
  ∫ w, f ((history r j).assemble (w,V)) ∂(history r j).law

theorem fiber_exists {f : Config (period r j) → ℂ} (h : Bounded (period r j) f) :
    Integrable (fun w => f ((history r j).assemble (w,V))) (history r j).law :=
  h.compose ((history r j).assemble.measurable.comp (measurable_id.prodMk measurable_const))

theorem fiber_add {f g : Config (period r j) → ℂ} (hf : Bounded (period r j) f)
    (hg : Bounded (period r j) g) :
    onFiber r j V (fun U => f U + g U) = onFiber r j V f + onFiber r j V g :=
  integral_add (fiber_exists r j V hf) (fiber_exists r j V hg)

variable (m : ℝ) (P Q : SourcePolynomial (refined r j))

theorem conditional_change (h : Regular (refined r j) P) (c : ℂ) :
    Bounded (period r j) (changeReading (refined r j) m P c) ∧
    onFiber r j V (changeReading (refined r j) m P c) =
      onFiber r j V (jacobianReading (refined r j) m P c) := by
  rw [change_equality]
  exact ⟨h.jacobian m c,rfl⟩

theorem conditional_ward (h : Regular (refined r j) P) (g : Regular (refined r j) Q) :
    onFiber r j V (testDensity (refined r j) m (fun U => variation (axialQ U) (P U) * Q U)) +
    onFiber r j V (testDensity (refined r j) m (fun U => P U * variation (axialQ U) (Q U))) +
    onFiber r j V (massReading (refined r j) m (P*Q)) =
    onFiber r j V (indexReading (refined r j) m (P*Q)) := by
  have hPQ : Regular (refined r j) (P * Q) := h.mul g
  have ha := (h.vary.mul g).read m
  have hb := (h.mul g.vary).read m
  rw [← fiber_add r j V ha hb,← fiber_add r j V (ha.add hb) (hPQ.mass m)]
  apply congrArg (onFiber r j V)
  funext U
  rw [← ward_equality]
  simp only [testDensity,Pi.mul_apply,variation_product,map_add,mul_add]

variable (A : Marks r) (p : Bra r.slots)

def transported : SourcePolynomial (refined r j) := fun U => transmit A j U p

theorem regular_transport : Regular (refined r j) (transported r j A p) :=
  regular_observable (transmit_observable A j (.const p))

theorem marked_physical {μ : ℝ} (h : finiteTest (refined r j) μ P) :
    (inserted A j (microscopic (refined r j) m P h)).read V p =
      onFiber r j V (testDensity (refined r j) m (transported r j A p * P)) := by
  rw [inserted_fiber]
  rfl

end XuGap.Su2Construction.Block
end
