import XuGap.FieldShell

/-!
# The three contributions to the error before taking the curl
-/

noncomputable section

open MeasureTheory Real Filter Topology

open scoped SchwartzMap FourierTransform ContDiff ENat InnerProductSpace

namespace XuGap

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable {P : ℝ → H →L[ℂ] H} {Ω : H}
    {S : ℝ} {A B : ℝ → ℝ → H →L[ℂ] H}

variable [CompleteSpace H] {χ : CompactTransfer} {v : Momentum}
    {R : ℝ} {w : ℂ} {Q : ℝ → H →L[ℂ] H}
    {M : ℝ → ℝ → ℝ → H →L[ℂ] H}
    {W Y Z : ℝ → ℝ → H →L[ℂ] H}
    {O V : Type} [Ring O] [Algebra ℂ O] [NormedAddCommGroup V] [NormedSpace ℝ V]

def displacementError (Q : ℝ → H →L[ℂ] H)
    (Z : ℝ → ℝ → H →L[ℂ] H) (M : ℝ → ℝ → ℝ → H →L[ℂ] H)
    (Y W : ℝ → ℝ → H →L[ℂ] H) (E s : ℝ) :=
  bandAct (Q E) false (Z E s + radialSum M E s) + Y E s - W E s

variable
    (p : TransferPatch χ v R)

end XuGap
