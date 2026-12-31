import LatticeGap.Nodes
import CoreEnergy
import LatticeGap.Sectors
import VacuumLorentz

/-!
# Clauses that follow from upstream's closed theorems

`LocalCore.cyclic` (overlap_translation_core_20261230): density of the local vectors in the norm gives density for all powers of the energy.
`VacuumBalance.vacuum_lor` (overlap_vacuum_recovery_20261230): one vacuum, invariant under translations, is invariant under the Lorentz group.
-/

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace Topology

open MeasureTheory Filter Complex GoT GoT.Theory LatticeGap

namespace LatticeDag

/-- The clauses of `Fields`, with density of the local vectors in the norm only. -/
structure NormFields (T : Theory) : Prop where
  vacuum_norm : ‖(T.Ω : T.H)‖ = 1
  vacuum_trans : ∀ x, T.U.trans x T.Ω = T.Ω
  field_bound : ∀ V, ∃ N : ℕ, ∀ k, ∃ (C : ℝ) (s : Finset (ℕ × ℕ)), ∀ (h : Test) v,
    ‖(T.U.energy k (T.field V h v) : T.H)‖ ≤
      C * s.sup (schwartzSeminormFamily ℂ E4 ℂ) h * ‖(T.U.energy (k + N) v : T.H)‖
  field_star : ∀ V (h h' : Test), (∀ x, h' x = conj (h x)) → ∀ v w : T.U.smooth,
    ⟪(w : T.H), (T.field V h v : T.H)⟫_ℂ = ⟪(T.field (T.star V) h' w : T.H), (v : T.H)⟫_ℂ
  field_trans : ∀ V y (h h' : Test), (∀ x, h' (x + y) = h x) → ∀ v : T.U.smooth,
    T.U.trans y (T.field V h v) =
      (T.field V h' ⟨T.U.trans y v, PoincareRep.trans_mem v.2 y⟩ : T.H)
  dense : LocalCore.Total T.U T.localVectors

/-- `NormFields` with the clauses that the gap theorem needs too. The clauses of `Fields`, with density of the local vectors in the norm only. -/
structure NormFieldsWithDer (T : Theory) : Prop where
  vacuum_norm : ‖(T.Ω : T.H)‖ = 1
  vacuum_trans : ∀ x, T.U.trans x T.Ω = T.Ω
  field_bound : ∀ V, ∃ N : ℕ, ∀ k, ∃ (C : ℝ) (s : Finset (ℕ × ℕ)), ∀ (h : Test) v,
    ‖(T.U.energy k (T.field V h v) : T.H)‖ ≤
      C * s.sup (schwartzSeminormFamily ℂ E4 ℂ) h * ‖(T.U.energy (k + N) v : T.H)‖
  field_star : ∀ V (h h' : Test), (∀ x, h' x = conj (h x)) → ∀ v w : T.U.smooth,
    ⟪(w : T.H), (T.field V h v : T.H)⟫_ℂ = ⟪(T.field (T.star V) h' w : T.H), (v : T.H)⟫_ℂ
  field_der : ∀ V μ (h h' : Test),
    (∀ x, h' x = fderiv ℝ h x (EuclideanSpace.single μ 1)) →
    T.field (T.der μ V) h = (if μ = 0 then -I else -1) • T.field V h'
  field_trans : ∀ V y (h h' : Test), (∀ x, h' (x + y) = h x) → ∀ v : T.U.smooth,
    T.U.trans y (T.field V h v) =
      (T.field V h' ⟨T.U.trans y v, PoincareRep.trans_mem v.2 y⟩ : T.H)
  dense : LocalCore.Total T.U T.localVectors

theorem NormFieldsWithDer.fields {T : Theory} (h : NormFieldsWithDer T) : FieldsWithDer T :=
  { h with cyclic := LocalCore.cyclic ⟨h.vacuum_trans, h.field_trans⟩ h.dense }

/-- `Relativity` from the covariance of the fields, the spectrum and one vacuum. -/
theorem relativity_of_unique {T : Theory} (ht : ∀ x, T.U.trans x T.Ω = T.Ω) (hu : VacuumUnique T)
    (sp : T.U.SpectrumIn forwardCone)
    (lor : ∀ V (A A' : SL2) (h h' : Test), A'.1 = A.1.map conj → (∀ x, h' (lorentz A x) = h x) → ∀ v : T.U.smooth,
      T.U.lor A (T.field V h v) = (T.field (T.rot (A, A') V) h' ⟨T.U.lor A v, PoincareRep.lor_mem v.2 A⟩ : T.H)) : Relativity T :=
  ⟨sp, VacuumBalance.vacuum_lor ht hu, lor⟩

end LatticeDag
