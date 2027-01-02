import Su2Spatial.LocalContacts

/-! Imposing invariance on the full polynomial includes spinor contractions
whose individual monomials need not be invariant. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace Thermal.Su2Construction
open ActualFiniteSU2OverlapU01 OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 700000
set_option maxRecDepth 4000

open Torus
variable {b d k : ℕ} {c a : BoxScalar} {P Q : BoxTest}

theorem physicalLocal.unit : physicalLocal b 1 := by
  refine ⟨localTest.unit,?_⟩
  intro r g U _
  simp

theorem physicalLocal.add (h : physicalLocal b P) (g : physicalLocal b Q) :
    physicalLocal b (P+Q) := ⟨h.1.add g.1,fun r => (h.2 r).add (g.2 r)⟩

theorem physicalLocal.mul (h : physicalLocal b P) (g : physicalLocal b Q) :
    physicalLocal b (P*Q) := ⟨h.1.mul g.1,fun r => (h.2 r).mul (g.2 r)⟩

theorem physicalLocal.smul (h : physicalLocal b P) (z : ℂ) :
    physicalLocal b (z • P) := ⟨h.1.smul z,fun r => (h.2 r).smul z⟩

theorem physicalLocal.translate {y : CoverSite} (h : physicalLocal b P) (hy : inCube d y) :
    physicalLocal (b+d) (fun r => moveSource r (Torus.translate y) (P r)) :=
  ⟨h.1.translate hy,fun r => (h.2 r).move _⟩

theorem physicalLocal.reflection (h : physicalLocal b P) :
    physicalLocal b (fun r => reflected r (P r)) :=
  ⟨h.1.reflection,fun r => (h.2 r).reflect⟩

theorem physicalLocal.change (h : physicalLocal b P) (z : ℂ) :
    physicalLocal b (fun r => chart r z (P r)) :=
  ⟨h.1.change z,fun r => (h.2 r).wick _⟩

theorem physicalLocal.compose (h : physicalLocal b P) (g : physicalLocal b Q) :
    physicalLocal b (fun r => composeChart r (P r) (Q r)) :=
  ⟨h.1.compose g.1,fun r => (h.2 r).product (g.2 r)⟩

theorem physicalLocal.times (F : Fin k → BoxTest) (t : Fin k → ℤ)
    (hf : ∀ i, physicalLocal b (F i)) :
    physicalLocal b (fun r => timeWord r (fun j => F j r) t) :=
  ⟨localTest.times F t (fun i => (hf i).1),
    fun r => time_word_invariant _ _ (fun j => (hf j).2 r)⟩

theorem physicalLocal.gauge (h : physicalLocal b P) (r : FixedRegulator) (m : ℝ)
    (g : SeaRoots.Frames r.geometry.n) (U : r.gaugeConfig) :
    testDensity r m (P r) (SeaRoots.gauge g U) = testDensity r m (P r) U :=
  invariant_density_test m (h.2 r) g U

end Thermal.Su2Construction
end
