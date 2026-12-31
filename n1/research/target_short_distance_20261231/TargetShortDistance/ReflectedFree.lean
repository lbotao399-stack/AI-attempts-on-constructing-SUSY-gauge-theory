import TargetShortDistance.GramLimit
import TargetShortDistance.WickNear

/-! Full rank only at a single reflected point, before the profiles are chosen. -/

namespace TargetReconstruction.ShortTest
open Complex MeasureTheory Filter Paper
open scoped Topology SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}
  {j : (Field → ℂ) →ₗ[ℂ] V}

abbrev PlaneKernel := IJ → (Fin 2 → Space) → ℂ

def lows : Fin 2 → Space := fun _ => base

def reflectPair (K : PlaneKernel) (u : IJ) (x : Fin 2 → Space) : ℂ :=
  K u ![flip (x 0),x 1]

def average2 (K : PlaneKernel) (p : ℕ) : Array2 := fun u => sample p lows (reflectPair K u)

def spot (K : PlaneKernel) : Array2 := fun u => reflectPair K u lows

variable {K : PlaneKernel}

theorem low_earlier {x : Fin 2 → Space} (hx : x ∈ Metric.closedBall lows (1/4)) :
    x 1 3 < flip (x 0) 3 := by
  have e (i : Fin 2) : |x i 3 + 1| ≤ 1/4 := by
    simpa [lows,base,time] using placed hx i
  rw [reverse_time]
  linarith [(abs_le.mp (e 0)).2,(abs_le.mp (e 1)).2]

def separatedPlane (K : PlaneKernel) : Prop :=
  ∀ u (x : Fin 2 → Space), x 1 3 < x 0 3 → ContinuousAt (K u) x

theorem near_reflection (h : separatedPlane K) (u : IJ) : Near lows (reflectPair K u) := by
  intro x hx
  have h0 : Continuous (fun y : Fin 2 → Space => ![flip (y 0),y 1]) := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact mirror.continuous.comp (continuous_apply 0)
    · exact continuous_apply 1
  exact ((h u ![flip (x 0),x 1] (low_earlier hx)).comp
    (f := fun y : Fin 2 → Space => ![flip (y 0),y 1]) h0.continuousAt).continuousWithinAt

open scoped ComplexOrder

theorem narrow_rank (h : separatedPlane K) (d : (gram (spot K)).PosDef)
    {v : Row} (ne : v ≠ 0) : ∀ᶠ p in atTop, contraction v (average2 K p) ≠ 0 := by
  have t : Tendsto (fun p => contraction v (average2 K p)) atTop
      (𝓝 (contraction v (spot K))) := by
    apply tendsto_finsetSum
    intro u _
    exact tendsto_const_nhds.mul (near_reflection h u).limit
  exact t.eventually_ne (rank d ne)

end
end TargetReconstruction.ShortTest
