import ActualOldReadingFitLiteralSmoothProbeSeparation432
import ReadingFit.Measured

/-! Literal actual collaborator Fourier/Taylor band table of
original Bands(4). Measured and smooth kernels retain their own
normalizations and widths. No arbitrary Symbol or new projection. -/
noncomputable section
namespace ReadingFit
open WeightTurn LatticeGap
variable {X Probe:Type}[AddCommGroup X][Module ℂ X]
variable (orders:Probe→List ℕ)
variable (component:∀n,∀a l,curvature (orders a)+weight l=n→
  actualOldPureLabelSpace432 n→ₗ[ℂ]ℂ)
variable (sample:Probe→X→ₗ[ℂ]ArrayRow)
variable (K:Kernel)(M:ℕ)[NeZero M]

/-- The actual Fields(3) Probe sample is the original complete
unprojected spinor coefficient with actual curvature link strikes.
The projected evaluation uses exactly the native physical
table (Band/Entries/Measured), including its lower terms. -/
def actualOldPhysicalPureRegisteredTests432
    (B:∀n,X→ActualOldFinitePhysicalProbeTensor432 n)
    (hRead:∀n,0<n→∀x a l e,
      component n a l e (B n x).label=tensor (table K M) (sample a x) l)
    (hEval:∀n,0<n→∀v:actualOldPureLabelSpace432 n,
      (∀a l e,component n a l e v=0)→∀Φ:Smooth,Φ.eval (v:Label).val=0)
    (turn:Module.End ℂ X)
    (before:∀a x,sample a (turn x)=rho (sample a x))
    (after:∀n,0<n→∀a l e v,
      component n a l e (actualOldPureLabelSpin432 n v)=phase l*component n a l e v):
    Tests X (fun n=>actualOldPureLabelSpace432 n):=
  actualOldPureRegisteredTests432 orders component (table K M) sample B hRead
    (actualOldRegisteredProbeSeparation432 orders component hEval)
    (physical_origin K M) turn before after

/-- Exact original projector coverage of every finite downward
spinor order list, not the individual projected phase identity. -/
theorem actualOldPhysicalPureReading_onto432(d:ℕ):
    (through d).map (project (table K M))=through d:=physical_onto K M d

end ReadingFit
