import Su2Iteration.Marks
import Su2Block.Physical

/-! The unmarked tower is repeated application of the same kernel to the full density. No reference to a normalized conditional expectation is needed. -/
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

variable (r : FixedRegulator)

def iterateBlock : (j : ℕ) → Density (period r j) → Density r.geometry.n
  | 0, D => D
  | j+1, D => iterateBlock j (block (n:=period r j) D)

theorem mark_one (D : Density n) : mark D (Observable.const (1 : Bra (Slot n))) = D := by
  have h : LinearMap.mulRight ℂ (1 : Bra (Slot n)) = LinearMap.id := by
    apply LinearMap.ext
    exact fun p => mul_one p
  simp only [mark,h,LinearMap.comp_id]

variable (j : ℕ) (D : Density (period r j))

theorem unmarked_image : inserted (unmarked r) j D = iterateBlock r j D := by
  induction j with
  | zero => exact mark_one D
  | succ j ih =>
    rw [inserted,iterateBlock,ih]
    exact congrArg (fun E => iterateBlock r j (block (n:=period r j) E)) (mark_one D)

theorem iterated_fiber (V : r.gaugeConfig) (p : Bra r.slots) :
    (iterateBlock r j D).read V p =
      ∫ w, let U := (history r j).assemble (w,V)
           D.read U (pull (dilation r j U) (covariance j) p) ∂(history r j).law := by
  rw [← unmarked_image,inserted_fiber]
  simp only [transmit_unmarked,chain_pull]

theorem iterated_total : total (iterateBlock r j D) = total D := by
  induction j with
  | zero => rfl
  | succ j ih => rw [iterateBlock,ih,block_total]

theorem iterated_physical (m : ℝ) (P : SourcePolynomial (refined r j)) {μ : ℝ}
    (h : finiteTest (refined r j) μ P) (V : r.gaugeConfig) (p : Bra r.slots) :
    (iterateBlock r j (microscopic (refined r j) m P h)).read V p =
      ∫ w, let U := (history r j).assemble (w,V)
           (gaugeDensity r.beta U:ℂ) * fieldKet U m
             (integrateNoise r.geometry.n (period r j) (covariance j)
               (ExteriorAlgebra.map (jointRow (dilation r j U).vecMulLinear) p *
                 ExteriorAlgebra.map (includeFine r.geometry.n (period r j)) (P U)))
        ∂(history r j).law := by
  rw [iterated_fiber]
  simp only [microscopic_read,(refinement r j).2.2,translation]

theorem iterated_event (m : ℝ) (P : SourcePolynomial (refined r j)) {μ : ℝ}
    (h : finiteTest (refined r j) μ P) {S : Set (refined r j).gaugeConfig}
    (hs : MeasurableSet S) :
    total (iterateBlock r j (restrict (microscopic (refined r j) m P h) hs)) /
      total (iterateBlock r j (microscopic (refined r j) m 1 (μ:=1) ⟨_,Presentation.unit _ _⟩)) =
      testIntegral (refined r j) m P S := by
  rw [iterated_total,iterated_total,← event_source _ _ _ _ hs]
  congr 1
  simp only [total,microscopic_empty,testDensity,Pi.one_apply,field_empty]
  rfl

end XuGap.Su2Construction.Block
end
