import SplitIndex.Replace

/-! Replacing a longitudinal shift by minus one creates exactly the zero-index summand. -/

noncomputable section

open Filter Topology Set Function
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate ComplexOrder
open XuGap.ActualU1WilsonGapAlgebraU01 XuGap.ActualU1PolarityConvergenceU01
open XuGap.ActualU1MatrixSpectralU01
open XuGap.ActualFiniteSU2OverlapU01 (signCoeff)
open IndexTransport
open WilsonCompare XuGap.ActualU1BlockShiftU01
namespace SplitIndex

variable {I : Type} [Fintype I] [DecidableEq I]

variable (W : WilsonFrame I) (μ : Fin 4)

def stop := place W μ (-1) (valid_one W).neg
def hold := place W μ 1 (valid_one W)

theorem stop_tight (h : Tight W) : Tight (stop W μ) := by
  apply place_tight h
  intro j _
  simp [Switch]

theorem hold_tight (h : Tight W) : Tight (hold W μ) := by
  apply place_tight h
  intro j _
  simp [Switch]

theorem stop_axis : (stop W μ).inc μ = (1 : Matrix I I ℂ) + 1 := by
  rw [inc_formula]
  have a : (stop W μ).T μ = -1 := by simp [stop,place]
  rw [a,star_neg,star_one,mul_neg,mul_one,mul_neg,mul_one,WilsonCompare.minus]
  abel

theorem stop_off {j : Fin 4} (h : j ≠ μ) : (stop W μ).inc j = W.inc j := by
  simp only [WilsonFrame.inc,WilsonFrame.lap,WilsonFrame.diff,stop,place,if_neg h]

theorem stop_h : (stop W μ).H = slide W μ 1 := by
  have s : ∑ i ∈ Finset.univ.erase μ, (stop W μ).inc i = across W μ := by
    exact Finset.sum_congr rfl (fun i p => stop_off W μ (Finset.mem_erase.mp p).1)
  rw [WilsonFrame.H,WilsonFrame.H0,← Finset.add_sum_erase _ _ (Finset.mem_univ μ),
    stop_axis,s,slide,one_smul]
  change W.chir * _ = _
  congr 1
  abel

theorem stop_index [Nonempty I] : signIndex (stop W μ).H = 0 := by
  rw [stop_h,empty_zero]

end SplitIndex

#print axioms SplitIndex.stop_tight
#print axioms SplitIndex.hold_tight
#print axioms SplitIndex.stop_axis
#print axioms SplitIndex.stop_off
#print axioms SplitIndex.stop_h
#print axioms SplitIndex.stop_index
