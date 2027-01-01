import ActualOldNativeRatioOccurrenceCore432
import ActualOldReversePhysicalAllWindowsUnified432
/-! Literal actual selected Gram/source and inherited full midpoint
windows in the original ordered ratio labels, one y and one g.
Selected endpoints are evaluated on the SAME held coordinate vector
and full internal Gram chain, not inverse of its marginal. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 ActualGeneratedSeedGeometry851 ActualSelectedGramWindowBinding851
  ActualPhysicalWindowResidual851 ActualSelectedWindowMean851 ActualFiniteSU2OverlapU01
open scoped Matrix BigOperators
noncomputable section
variable {N:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
variable {I R:Type}[Fintype I][DecidableEq I][Fintype R]
variable (w:Windows I (Link N.val×Fin 3))(A:Rows (Link N.val×Fin 3) R)
local notation "Gram"=>fullSelectedGram w A
local notation "Src"=>fullSelectedSource w A


def actualOldNativeHeldRatioExponent432(L:ℕ)(r y:ℝ)(z:I→ℝ)(q:RatioLabel (Link N.val×Fin 3) I):ℂ:=
    ratioExponent (fullSelectedGram w A) (actualOldReversePhysicalAllWindows432 (N:=N) L r) (fullSelectedSource w A) (y:ℂ) (Real.sqrt y)⁻¹ w.loc z q
def actualOldNativeHeldRatioMayer432(L:ℕ)(r y:ℝ)(z:I→ℝ)(q:RatioLabel (Link N.val×Fin 3) I):ℂ:=
    Complex.exp (actualOldNativeHeldRatioExponent432 w A L r y z q)-1
theorem actualOldNativeHeldRatioEndpointOnly432(L:ℕ)(r y:ℝ)(z z':I→ℝ)(q:RatioLabel (Link N.val×Fin 3) I)
    (h:∀i∈ratioEndpoints q,z i=z' i):
    actualOldNativeHeldRatioMayer432 w A L r y z q=
      actualOldNativeHeldRatioMayer432 w A L r y z' q:=by
  unfold actualOldNativeHeldRatioMayer432 actualOldNativeHeldRatioExponent432
  cases q with
  | linear i=>
    have hi:=h i (by simp [ratioEndpoints])
    simp [ratioExponent,ratioEndpoints,hi]
  | quadratic i j x l=>
    have hi:=h i (by simp [ratioEndpoints])
    have hj:=h j (by simp [ratioEndpoints])
    simp [ratioExponent,ratioEndpoints,hi,hj]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeHeldRatioEndpointOnly432
