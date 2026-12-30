import XuGap.TimelikeKernel

/-!
# Applying the full superalgebra to the strict inner estimates
-/

noncomputable section

open MeasureTheory Real Filter Topology

open scoped SchwartzMap FourierTransform ContDiff ENat InnerProductSpace

namespace XuGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable {D : Submodule ℂ H} {F P : ℝ → H →L[ℂ] H} (S : Superalgebra D)
  (r : EnergyCut (S.P 0) F)

def Superalgebra.bandQ (i : Fin 2) (E : ℝ) : H →L[ℂ] H :=
  if h : 0 ≤ E then S.cutQ r h i else 0

def Superalgebra.bandBar (i : Fin 2) (E : ℝ) : H →L[ℂ] H :=
  if h : 0 ≤ E then S.cutBar r h i else 0

variable [CompleteSpace H] {j : ℝ} {v : Momentum} {A : ℝ → Momentum → H →L[ℂ] H}

end XuGap
