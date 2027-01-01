import XuGap.HookCartesian

/-!
# Lorentzian metric and oriented Hodge components in the Pauli basis
-/

noncomputable section

open MeasureTheory Real Filter Topology

open scoped ComplexConjugate SchwartzMap FourierTransform ContDiff ENat InnerProductSpace

namespace XuGap

variable {Y : Type*} [AddCommGroup Y] [Module ℂ Y]

def readTwo (B : SpinSlot → SpinSlot → Y) (μ ν : Fin 4) :=
  pauliRead μ (fun x => pauliRead ν (B x))

/- For orientation ε₀₁₂₃ = 1. Antisymmetrize an unrestricted table
before taking the star. All six signs are fixed by this computation. -/

end XuGap
