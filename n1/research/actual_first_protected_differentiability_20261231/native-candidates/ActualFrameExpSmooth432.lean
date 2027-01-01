import ActualFrameScalarSeriesEntire432
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FunProp

/-! Entire smoothness of the literal Pauli exponential. Prove
entrywise for finite matrix carrier, avoiding any dependence on
which equivalent matrix operator norm is chosen. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01
open scoped BigOperators Matrix

theorem actualFrameExpSmooth432 : ContDiff ℝ ⊤ actualFrameExp := by
  have hs:ContDiff ℝ ⊤ (fun v:Fin 3→ℝ=>∑ c:Fin 3,v c^2):=by
    fun_prop
  have hc:ContDiff ℝ ⊤ (fun v:Fin 3→ℝ=>
      (actualFrameCosSeries (∑ c:Fin 3,v c^2):ℂ)):=
    Complex.ofRealCLM.contDiff.comp (actualFrameCosSeriesSmooth432.comp hs)
  have hsi:ContDiff ℝ ⊤ (fun v:Fin 3→ℝ=>
      (actualFrameSincSeries (∑ c:Fin 3,v c^2):ℂ)):=
    Complex.ofRealCLM.contDiff.comp (actualFrameSincSeriesSmooth432.comp hs)
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro j
  have hl:ContDiff ℝ ⊤ (fun v:Fin 3→ℝ=>∑ c:Fin 3,(v c:ℂ)*colorBasis c i j):=by
    apply ContDiff.sum
    intro c hc
    exact (Complex.ofRealCLM.contDiff.comp (contDiff_apply c)).mul contDiff_const
  simpa [actualFrameExp,actualFrameLie,Matrix.smul_apply,Matrix.add_apply,
    Finset.sum_apply,smul_eq_mul] using
      (hc.mul (contDiff_const (c:=(1:Mat2) i j))).add (hsi.mul hl)

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFrameExpSmooth432
