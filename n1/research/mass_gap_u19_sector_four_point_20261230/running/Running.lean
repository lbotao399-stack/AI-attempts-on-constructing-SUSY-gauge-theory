import SectorRunning.Raw
import SectorRunning.Levels

/-! From the uncentred time-axis values to the exact LogRunning predicate. -/
noncomputable section
namespace SectorRunning
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology MeasureTheory GoT GoT.Theory LatticeGap
open scoped InnerProductSpace ComplexConjugate
variable {T : Theory} {D : Decomposition T}
open SectorFourth
variable {V : Six → T.L}

theorem PairData.log (a : PairData T V) (hv : ∀ p, V p ∈ T.dim 6) (l : Levels)
    (h₁ : Tendsto (fun n => a.values (l.d false n) 0 (2 * l.d false n)) atTop
      (𝓝 ((1/64:ℂ) • (1:Mat))))
    (h₂ : Tendsto (fun n => a.values (l.d false n) (l.d false n) (2 * l.d false n))
      atTop (𝓝 (1:Mat)))
    (h₃ : Tendsto (fun n => a.values (l.d false n) 0 (l.d false n + l.d true n))
      atTop (𝓝 (1:Mat)))
    (h₄ : Tendsto (fun n => a.values (l.d true n) (l.d false n) (l.d false n + l.d true n))
      atTop (𝓝 (1:Mat))) : LogRunning T := by
  refine ⟨V,a.F,l.d false,l.d true,1,hv,a.connected,l.unit false,l.unit true,
    l.small false,l.logs,by simp,by simp,?_,?_,?_,?_⟩
  · exact a.remove (x := fun _ => 0) (y := fun n => 2 * l.d false n) (l.right false) h₁
  · exact a.remove (x := l.d false) (y := fun n => 2 * l.d false n) (l.right false) h₂
  · exact a.remove (x := fun _ => 0) (y := fun n => l.d false n + l.d true n) (l.right false) h₃
  · exact a.remove (x := l.d false) (y := fun n => l.d false n + l.d true n) (l.right true) h₄

#print axioms SectorRunning.PairData.log

end SectorRunning
end
