import XuGap.WardLinkFlowOps
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.Module.Star

/-! # Recovering a derivative field from finitely many coordinates -/

noncomputable section
open Filter
open scoped Topology
namespace XuGap.Measured

variable {Ω : Type} [TopologicalSpace Ω] {T : LinkFlow Ω} {x : Ω}
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Ω → E}

theorem Along.linear (h : Along T f x) (L : E →L[ℝ] F) :
    Along T (fun w => L (f w)) x :=
  h.comp L.contDiff.contDiffAt

theorem Along.adjoint [StarAddMonoid E] [StarModule ℝ E] [ContinuousStar E]
    (h : Along T f x) : Along T (fun w => star (f w)) x :=
  h.linear (starL' ℝ : E ≃L[ℝ] E).toContinuousLinearMap

theorem Along.real {z : Ω → ℂ} (h : Along T z x) :
    Along T (fun w => (z w).re) x := h.linear Complex.reCLM

theorem Along.toComplex {z : Ω → ℝ} (h : Along T z x) :
    Along T (fun w => (z w : ℂ)) x := h.linear Complex.ofRealCLM

theorem along_pi {I : Type} [Fintype I] {p : Ω → I → E}
    (h : ∀ i, Along T (fun w => p w i) x) : Along T p x := by
  apply along_of_field (d := fun w i => velocity T (fun z => p z i) w)
    (continuousAt_pi.mpr fun i => (h i).1)
    (continuousAt_pi.mpr fun i => (h i).2.1)
  filter_upwards [eventually_all.mpr fun i => (h i).2.2] with y hy
  exact hasDerivAt_pi.mpr hy

#print axioms XuGap.Measured.Along.linear
#print axioms XuGap.Measured.Along.adjoint
#print axioms XuGap.Measured.Along.real
#print axioms XuGap.Measured.Along.toComplex
#print axioms XuGap.Measured.along_pi

end XuGap.Measured
