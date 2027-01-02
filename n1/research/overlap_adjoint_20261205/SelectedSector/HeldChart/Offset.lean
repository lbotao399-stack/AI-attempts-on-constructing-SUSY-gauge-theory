import HeldChart.Mask
import HeldChart.Array

/-! The moving logarithm sees a single fixed realized link. Projection to any colour component preserves its positive-order bound. -/
namespace XuGap.HeldChart
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 Matrix NormedSpace Filter Topology
open scoped Matrix Matrix.Norms.Operator ContDiff
open MeasureTheory Set

open WickJets
variable {J ι E : Type} [Fintype J] [Fintype ι] [DecidableEq J]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (coord : J × Fin 3 ≃ ι) (s : Finset J) (u : E) (U : E → J → SU2)
    (a : E → J → Fin 3 → ℝ) {g : ℝ} {S : Set (ι → ℝ)}
    {K : ℕ} {t D B C R : ℝ}

omit [Fintype J] [DecidableEq J] [NormedSpace ℝ E] [NormedAddCommGroup E] in
theorem basis_cont (i : J) : Continuous (fun z : S => basepoint coord u a g z.val i) := by
  have c := (continuous_apply i).comp ((blocks coord).continuous.comp
    (continuous_subtype_val (p := fun z => z ∈ S)))
  exact continuous_const.add ((continuous_const (y := g)).smul c)

omit [Fintype J] [DecidableEq J] [NormedSpace ℝ E] [NormedAddCommGroup E] in
theorem offset_measured (i : ι) (w : E) :
    Measurable (fun z : S => displacement coord u U a g z i w) := by
  let j := (coord.symm i).1
  exact ((continuous_apply (coord.symm i).2).comp
    (((translate (relative u U w j)).continuous.comp (basis_cont (S := S) (g := g) coord u a j)).sub
      continuous_const)).measurable

omit [Fintype J] [DecidableEq J] [NormedSpace ℝ E] [NormedAddCommGroup E] in
theorem haar_measured (i : s) (w : E) :
    Measurable (fun z : S => haar coord s u U a g z i w) := by
  exact (smooth_density.continuous.comp ((translate (relative u U w i.val)).continuous.comp
    (basis_cont (S := S) (g := g) coord u a i.val))).measurable

def fixed (g : ℝ) (z : S) (i : J) := link (basepoint coord u a g z.val i) * U u i

omit [Fintype J] [DecidableEq J] [NormedSpace ℝ E] [NormedAddCommGroup E] in
theorem at_link (z : S) (i : J) (w : E) :
    translation (relative u U w i) (basepoint coord u a g z.val i) =
      logarithm (fundamental (fixed coord u U a g z i * (U w i)⁻¹)) := by
  rw [translation,relative,fixed,_root_.mul_assoc]

end
end XuGap.HeldChart
#print axioms XuGap.HeldChart.basis_cont
#print axioms XuGap.HeldChart.offset_measured
#print axioms XuGap.HeldChart.haar_measured
#print axioms XuGap.HeldChart.fixed
#print axioms XuGap.HeldChart.at_link
