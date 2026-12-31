import TargetWindowComparison.Estimate
import TargetShortDistance.PlaneRank
import TargetShortDistance.Physical

/-! Each normalized mixed bilinear word on the fixed box, and each reflected cross term. -/

namespace TargetReconstruction.ShortTest
open Complex MeasureTheory Filter Paper
open scoped Topology SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}
  {j : (Field → ℂ) →ₗ[ℂ] V}

variable {s : Scales}

def planeLabels (j : (Field → ℂ) →ₗ[ℂ] V) (a : Running s) (r : IJ) (n : ℕ) : Fin 2 → V :=
  ![normalized a j n false r.1,normalized a j n true r.2]

def planeTarget (c : ℝ) (r : IJ) : Config 2 → ℂ := reflectPair (freePlane c) r

structure PlaneTests (o : Ops V) (G : Points V) (j : (Field → ℂ) →ₗ[ℂ] V)
    (a : Running s) (c : ℝ) : Prop where
  one : ∀ r, Ordinary G s Chart.pairChart (planeLabels j a r) (planeTarget c r)
  mixed : ∀ r t, Crossed o G s 2 Chart.pairChart (planeLabels j a r) (planeLabels j a t)
    (planeTarget c r) (planeTarget c t)

theorem plane_tests (s : Scales) (p k n : ℕ) :
    tests s n ((Chart.pairChart.twoSides (separation 2 k)).profile p) =
      echoTests (gap s 2 k n) (pack s n (hi p)) (pack s n (lo p)) := by
  let d := separation 2 k
  change tests s n _ = echoTests (d * s.r n) _ _
  rw [echoTests,image_pack,image_pack]
  funext i
  fin_cases i <;> rfl

theorem mixed_labels (o : Ops V) (j : (Field → ℂ) →ₗ[ℂ] V) (a : Running s)
    (r t : IJ) (n : ℕ) : extended o (planeLabels j a r n) (planeLabels j a t n) =
      cross o (normalized a j n false) (normalized a j n true) r t := by
  funext i
  fin_cases i <;> rfl

theorem mixed_value (o : Ops V) (G : Points V) (j : (Field → ℂ) →ₗ[ℂ] V)
    (a : Running s) (r t : IJ) (p : ℕ) (i : ℕ × ℕ) :
    crossedValue o G s 2 Chart.pairChart (planeLabels j a r) (planeLabels j a t) p i =
      doubles o G j a p i.1 i.2 r t := by
  rw [crossedValue,Chart.reads,mixed_labels,plane_tests]
  rfl

variable {a : Running s} {c : ℝ}

theorem PlaneTests.mean (h : PlaneTests o G j a c) (E : Away G) (p : ℕ) (r : IJ) :
    Tendsto (fun n => means G j a p n r) atTop (𝓝 (average2 (freePlane c) p r)) :=
  Chart.close E (Chart.pair_layout 0) (near_reflection (plane_regular c) r) (h.one r) p

theorem PlaneTests.doubled (h : PlaneTests o G j a c) (E : Away G) (p : ℕ) (r t : IJ) :
    Tendsto (fun i : ℕ × ℕ => doubles o G j a p i.1 i.2 r t) stages
      (𝓝 (separate (average2 (freePlane c) p) r t)) := by
  have n := near_reflection (plane_regular c)
  refine ((h.mixed r t).limit E (Chart.pair_layout 0) (n r) (n t) p).congr ?_
  exact fun i => mixed_value o G j a r t p i

end
end TargetReconstruction.ShortTest
