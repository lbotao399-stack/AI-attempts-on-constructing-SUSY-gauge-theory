import Su2Spatial.Grading

/-! Integer translations and reversal act on each factor before multiplication. Gauge invariance is required of the full polynomial. -/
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
variable {r : ℕ → FixedRegulator} {m : ℝ}

theorem cellTest.time (h : cellTest b P) (t : ℤ) :
    cellTest (b+t.natAbs) (fun r => timeShift r t (P r)) := by
  apply h.translate (y:=timeVector t)
  intro j
  unfold timeVector
  split <;> simp

theorem cellTest.times (F : Fin k → BoxTest) (t : Fin k → ℤ)
    (hf : ∀ i, cellTest b (F i)) :
    ∃ d, cellTest d (fun r => timeWord r (fun j => F j r) t) := by
  induction k with
  | zero =>
    simp only [timeWord,List.ofFn_zero,List.prod_nil]
    exact ⟨0,cellTest.unit⟩
  | succ k ih =>
    obtain ⟨d,g⟩ := ih (fun j => F j.succ) (fun j => t j.succ) (fun j => hf j.succ)
    simp only [timeWord,List.ofFn_succ,List.prod_cons]
    exact ⟨max (b+(t 0).natAbs) d,(((hf 0).time (t 0)).mono (le_max_left _ _)).mul
      (g.mono (le_max_right _ _))⟩

theorem physicalCell.unit : physicalCell b 1 := by
  refine ⟨cellTest.unit,?_⟩
  intro r g U _
  simp

theorem physicalCell.add (h : physicalCell b P) (g : physicalCell b Q) :
    physicalCell b (P+Q) := ⟨h.1.add g.1,fun r => (h.2 r).add (g.2 r)⟩

theorem physicalCell.mul (h : physicalCell b P) (g : physicalCell b Q) :
    physicalCell b (P*Q) := ⟨h.1.mul g.1,fun r => (h.2 r).mul (g.2 r)⟩

theorem physicalCell.smul (h : physicalCell b P) (z : ℂ) :
    physicalCell b (z • P) := ⟨h.1.smul z,fun r => (h.2 r).smul z⟩

theorem physicalCell.translate {y : CoverSite} (h : physicalCell b P) (hy : inCell d y) :
    physicalCell (b+d) (fun r => moveSource r (Torus.translate y) (P r)) :=
  ⟨h.1.translate hy,fun r => (h.2 r).move _⟩

theorem physicalCell.reflection (h : physicalCell b P) :
    physicalCell (b+1) (fun r => reflected r (P r)) :=
  ⟨h.1.reflection,fun r => (h.2 r).reflect⟩

theorem physicalCell.change (h : physicalCell b P) (z : ℂ) :
    physicalCell b (fun r => chart r z (P r)) :=
  ⟨h.1.change z,fun r => (h.2 r).wick _⟩

theorem physicalCell.compose (h : physicalCell b P) (g : physicalCell b Q) :
    physicalCell b (fun r => composeChart r (P r) (Q r)) :=
  ⟨h.1.compose g.1,fun r => (h.2 r).product (g.2 r)⟩


theorem physicalCell.times (F : Fin k → BoxTest) (t : Fin k → ℤ)
    (hf : ∀ i, physicalCell b (F i)) :
    ∃ d, physicalCell d (fun r => timeWord r (fun j => F j r) t) := by
  obtain ⟨d,h⟩ := cellTest.times F t (fun i => (hf i).1)
  exact ⟨d,h,fun r => time_word_invariant _ _ (fun j => (hf j).2 r)⟩

theorem physicalCell.spatial (h : physicalCell b P) : physicalLocal b P :=
  ⟨h.1.spatial,h.2⟩

end Thermal.Su2Construction
end
