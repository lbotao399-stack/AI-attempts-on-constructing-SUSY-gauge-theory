import TargetWindowComparison.Chart
import TargetWindowComparison.Control
import TargetShortDistance.ReflectedFree

/-! From uniform convergence of scaled point functions to a one-word value. -/

namespace TargetReconstruction.ShortTest
open Complex MeasureTheory Filter Paper
open scoped Topology SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}
  {j : (Field → ℂ) →ₗ[ℂ] V}

variable {m : ℕ} {s : Scales}

namespace Chart

def direct (z : Fin m → Space) : Chart m where
  z := z
  e _ := Homeomorph.refl _
  profile p i := testAt p (z i)
  preserves _ := MeasurePreserving.id _
  evaluates _ _ _ := rfl

def pairChart : Chart 2 where
  z := lows
  e := ![mirror.toHomeomorph,Homeomorph.refl _]
  profile p := ![hi p,lo p]
  preserves i := by
    fin_cases i
    · exact mirror_preserves
    · exact MeasurePreserving.id _
  evaluates p i x := by
    fin_cases i
    · exact (pair_reflect p x).trans (Complex.conj_ofReal _)
    · rfl

theorem pair_pos (x : Fin 2 → Space) :
    pairChart.positions x = ![flip (x 0),x 1] := by
  funext i
  fin_cases i <;> rfl

theorem pair_layout (p : ℕ) : Layout 2 (pairChart.profile p) :=
  Layout.two (pair_sep p) (hi_bound p) (lo_bound p)

theorem close {a : Chart m} {R : ℝ} (E : Away G) (L : Layout R (a.profile 0))
    {v : ℕ → Fin m → V} {K : (Fin m → Space) → ℂ} (h : Near a.z K)
    (b : TendstoUniformlyOn (fun n => a.scaled G s n (v n)) K atTop
      (Metric.closedBall a.z (1/4))) (p : ℕ) :
    Tendsto (a.reads G s v p) atTop (𝓝 (sample p a.z K)) := by
  refine (tested_limit p (fun n => a.regular E L s n (v n)) h b).congr ?_
  exact fun n => (a.sample_eq G s v p n).symm

end Chart

end
end TargetReconstruction.ShortTest
