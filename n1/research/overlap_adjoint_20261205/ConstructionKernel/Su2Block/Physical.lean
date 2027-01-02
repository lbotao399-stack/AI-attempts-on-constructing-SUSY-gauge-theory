import Su2Block.Events
import Su2Block.Gauge
import Su2Construction.TestBound

/-! The actual overlap pushforward. The bare gauge factor and the original ordered fermion integral stay inside the conditional integral on each coarse configuration. -/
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

variable (r : FixedRegulator) (m : ℝ)

def imageDensity (P : SourcePolynomial (fineRegulator r)) {μ : ℝ}
    (h : finiteTest (fineRegulator r) μ P) : Density r.geometry.n :=
  block (n:=r.geometry.n) (microscopic (fineRegulator r) m P h)

theorem image_read (P : SourcePolynomial (fineRegulator r)) {μ : ℝ}
    (h : finiteTest (fineRegulator r) μ P) (V : r.gaugeConfig) (p : Bra r.slots) :
    (imageDensity r m P h).read V p =
    ∫ w, let U := rebuild V w
         (gaugeDensity r.beta U:ℂ) * fieldKet U m
           (integrateNoise r.geometry.n (r.geometry.n*3) (1/3)
             (ExteriorAlgebra.map (jointRow (mean U).vecMulLinear) p *
               ExteriorAlgebra.map (includeFine r.geometry.n (r.geometry.n*3)) (P U)))
      ∂fiberHaar r.geometry.n := by
  simp only [positive_kernel]
  rfl

theorem image_total (P : SourcePolynomial (fineRegulator r)) {μ : ℝ}
    (h : finiteTest (fineRegulator r) μ P) :
    total (imageDensity r m P h) =
      ∫ U, testDensity (fineRegulator r) m P U ∂linkMeasure (r.geometry.n*3) := by
  rw [imageDensity,block_total,total]
  exact integral_congr_ae (.of_forall fun U => microscopic_empty (fineRegulator r) m P h U)

def imageVacuum : Density r.geometry.n :=
  imageDensity r m 1 (μ:=1) ⟨_,Presentation.unit _ _⟩

theorem image_partition :
    total (imageVacuum r m) = denominator (n:=r.geometry.n*3) r.beta m := by
  rw [imageVacuum,image_total]
  simp only [testDensity,Pi.one_apply,field_empty]
  rfl

theorem image_positive (hm : 0 ≤ m) :
    0 < (total (imageVacuum r m)).re ∧ (total (imageVacuum r m)).im = 0 := by
  rw [image_partition]
  exact ⟨positive_partition (fineRegulator r) m hm,(partition_law (fineRegulator r) m hm).2.1⟩

theorem image_sources (P : SourcePolynomial (fineRegulator r)) {μ : ℝ}
    (h : finiteTest (fineRegulator r) μ P) {S : Set (fineRegulator r).gaugeConfig}
    (hs : MeasurableSet S) :
    total (block (n:=r.geometry.n) (restrict (microscopic (fineRegulator r) m P h) hs)) /
      total (imageVacuum r m) = testIntegral (fineRegulator r) m P S := by
  rw [block_total,image_partition]
  exact event_source _ _ _ _ hs

theorem image_measured (Q : ActualU1FiniteSourceRequest (fineRegulator r))
    (c : (fineRegulator r).gaugeConfig → ℂ) {μ : ℝ}
    (h : finiteTest (fineRegulator r) μ (insertion (fineRegulator r) c Q.rows))
    {S : Set (fineRegulator r).gaugeConfig} (hs : MeasurableSet S) :
    total (block (n:=r.geometry.n) (restrict (microscopic (fineRegulator r) m
      (insertion (fineRegulator r) c Q.rows) h) hs)) / total (imageVacuum r m) =
        measured (fineRegulator r) m Q c S := by
  rw [image_sources,test_on_word]

end XuGap.Su2Construction.Block
end
