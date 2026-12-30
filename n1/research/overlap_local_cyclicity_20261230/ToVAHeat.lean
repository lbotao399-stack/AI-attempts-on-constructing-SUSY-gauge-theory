import ToVAClaim
import ToVStable
import FdDomainUniform
import FdDomainAdjoint

/-! The local hull and its orthogonal complement reduce heat evolution. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open GoT GoT.Theory ChiralValues InsertionEstimate FieldReconstruction EuclideanTotal
namespace SharpCyclic

theorem translates {T : Theory} {I : Type} {E : I → T.U.smooth} {A : MatrixForm T}
    {F : OperatorField T} (vac : ∀ x, T.U.trans x T.Ω = T.Ω)
    (plane : PlaneField E A F) : LocalCore.Translations (withField T F) :=
  ⟨vac,plane.2.2.2.1⟩

theorem heat_orth : HeatOrthClaim := by
  intro T I E A F B vac plane t h w hw
  intro x hx
  rw [← heat_symm B h]
  exact hw _ (symbol_mem (translates vac plane) B (heat_bdd h.le) hx)

theorem orth_dense : OrthDenseClaim := by
  intro T I E A F B vac plane w hw
  have h (n : ℕ) : (0 : ℝ) < 1/((n : ℝ)+1) := by positivity
  exact ⟨fun n => warm B (h n) w,fun n => heat_orth B vac plane (h n) hw,thermal_sequence B w⟩

#print axioms SharpCyclic.translates
#print axioms SharpCyclic.heat_orth
#print axioms SharpCyclic.orth_dense
end SharpCyclic
