import ActualOldFrameScalarSeriesEntire432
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

theorem actualFrameExpEntrySmooth432 (i j:Fin 2) : ContDiff ℝ ⊤ (fun v=>actualFrameExp v i j) := by
  have hs:ContDiff ℝ ⊤ (fun v:Fin 3→ℝ=>∑ c:Fin 3,v c^2):=by
    fun_prop
  have hc:ContDiff ℝ ⊤ (fun v:Fin 3→ℝ=>
      (actualFrameCosSeries (∑ c:Fin 3,v c^2):ℂ)):=
    Complex.ofRealCLM.contDiff.comp (actualFrameCosSeriesSmooth432.comp hs)
  have hsi:ContDiff ℝ ⊤ (fun v:Fin 3→ℝ=>
      (actualFrameSincSeries (∑ c:Fin 3,v c^2):ℂ)):=
    Complex.ofRealCLM.contDiff.comp (actualFrameSincSeriesSmooth432.comp hs)
  have hl:ContDiff ℝ ⊤ (fun v:Fin 3→ℝ=>∑ c:Fin 3,(v c:ℂ)*colorBasis c i j):=by
    apply ContDiff.sum
    intro c hc
    have hv:ContDiff ℝ ⊤ (fun v:Fin 3→ℝ=>v c):=by fun_prop
    exact (Complex.ofRealCLM.contDiff.comp hv).mul contDiff_const
  simpa [actualFrameExp,actualFrameLie,Matrix.smul_apply,Matrix.add_apply,
    Finset.sum_apply,Matrix.sum_apply,Complex.real_smul,smul_eq_mul] using
      (hc.mul (contDiff_const (c:=(1:Mat2) i j))).add (hsi.mul hl)

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFrameExpEntrySmooth432
