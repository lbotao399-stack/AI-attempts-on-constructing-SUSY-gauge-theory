import XuGap.PhysicalSmear
import XuGap.SmallMeasurement

/-!
# The physical lift with both sets of auxiliary hypotheses discharged

The selected labels are those of a real tensor. The only quantitative
inputs are the two D.1 estimates for these same fields. Both the
smearing identities and the uniform small-region bound are derived.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable {H ι L : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Group L] [TopologicalSpace L] {S : JointSpectrum H}
  (X : ContinuumSector S L ι)

variable {κ : Type*} [Fintype κ] [Nonempty κ]

theorem ContinuumSector.sector_lift
    (l : OperatorLocality X.fields) (w : WardLocality X.fields)
    (i : κ → ι) (ha : ∀ j, X.fields.conjugate (i j) = i j)
    (h : ∀ j, ∃ e₀ C : ℝ, 0 < e₀ ∧
      ∀ e, 0 < e → e ≤ e₀ → ‖originOp (X.fields.form (i j)) e‖ ≤ C * e^5)
    (hv : ∀ j, StrictVacuum (originOp (X.fields.form (i j))) X.fields.vacuum) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ E in 𝓝[>] (0:ℝ),
      magnitude (fun j => originOp (X.fields.form (i j))) E ≤ δ * E^5 := by
  refine physical_lift h ha X.ground (fun j => ?_) hv (fun j => X.uniform_ball l w (i j))
  obtain ⟨e₀,C,he,hc⟩ := h j
  obtain ⟨B,n,hb⟩ := origin_growth _ he hc
  exact X.smear_identities hb

#print axioms XuGap.ContinuumSector.sector_lift

end XuGap
