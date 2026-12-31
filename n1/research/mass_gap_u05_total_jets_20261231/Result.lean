import TotalJets.Fourier
import TotalJets.Recovery
import TotalJets.Relations
import DerivativeFields.Result

/-! # Five laws on the original classical quotient and lattice coefficient family -/

noncomputable section
namespace TotalJets
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000

open Filter Topology Function LatticeGap
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag.Symmetry
open scoped ContDiff
variable {n : ℕ} {P Q : Raw} {μ ν : Fin 4}
open GoT hiding eps
open LatticeDag LatticeDag.OneMap DerivativeFields
variable {tr : Trajectory} {R : Renormalization tr} {F : Fam} {γ : List (Fin 4)}
variable {V W : Label} {i N : ℕ}

/-! Canonical derivatives, prescribed columns, and a faithful lift on all positive gluino degrees. -/

open LatticeDag.Ordered LatticeDag.Construct

def ClassicalLaw : Prop :=
  (∀ μ V, Differentiates μ V (derivLabel μ V)) ∧
  (∀ μ, Raises (D μ) ∧ Axial μ (D μ)) ∧
  (∀ μ ν V, D μ (D ν V) = D ν (D μ V)) ∧
  ∀ p : Poly, p ≠ 0 → Injective (applyPoly p)

theorem classical_law : ClassicalLaw :=
  ⟨deriv_germ,fun μ => ⟨D_level μ,D_axial μ⟩,D_comm,fun _ h => poly_injective h⟩

def DerivativeLaw : Prop :=
  ∀ (P₀ : Programme) (O : Selection P₀.R → Moves) (Y : Ordered.Fields P₀),
    Compatible Y.R → Goal P₀ (install O (fun _ => D) (fun _ => D_level)) Y

theorem derivative_law : DerivativeLaw := fun _ O _ h => Compatible.goal O h

def ColumnLaw : Prop :=
  (Syzygies ↔ GaugeRelations) ∧ (Syzygies ↔ ∀ n, defect n = 0) ∧
  (∀ n, ∀ U ∈ relations n, U - each Z U ∈ generated n) ∧
  ∀ (tr : Trajectory) (q : ℕ → Module.End ℂ Label) (J : ℕ → Renormalization tr),
    Splits q → Seeds J → GaugeRelations →
      ∃! R, Compatible R ∧ OneMap.Covariant R ∧ Matches q J R

theorem column_law : ColumnLaw :=
  ⟨reduce_to_gauge,syzygies_iff,fun _ _ h => remove_gluinos h,
    fun _ _ _ s b g => (reduce_to_gauge.mpr g).unique s b⟩

def ExtensionLaw : Prop :=
  ∀ (tr : Trajectory) (q : ℕ → Module.End ℂ Label) (J : ℕ → Renormalization tr)
    (B : Label →ₗ[ℂ] Fam), Aligned q → Seeds J → (∀ n, Fixed B (fam (J n))) →
      (GaugeLaw B ↔ ∃! R, Solves q J B R)

theorem extension_law : ExtensionLaw := fun _ _ _ _ s b f => completion_iff s b f

def RecoveryLaw : Prop :=
  ∃ q, Aligned q ∧ ∃ b, Represents b ∧ ∀ tr : Trajectory,
    ∃ R : Renormalization tr, Lifted q R ∧ Compatible R ∧ OneMap.Covariant R ∧
      (∀ i N V, decode b (fam R V i N) = V - Z V) ∧
      (∀ i N V, fam R V i N = 0 ↔ V = Z V) ∧
      ∀ i N, fam R (singlet 0 1) i N ≠ 0

theorem recovery_law : RecoveryLaw := by
  obtain ⟨q,sp⟩ := aligned_exists
  obtain ⟨b,r⟩ := retraction
  refine ⟨q,sp,b,r,fun tr => ?_⟩
  obtain ⟨R,h⟩ := construct tr sp
  exact ⟨R,h,h.compatible,h.covariant,h.recover sp r,h.kernel sp,h.nonzero sp⟩

def Claim : Prop := ClassicalLaw ∧ DerivativeLaw ∧ ColumnLaw ∧ ExtensionLaw ∧ RecoveryLaw

theorem verified : Claim :=
  ⟨classical_law,derivative_law,column_law,extension_law,recovery_law⟩

#print axioms TotalJets.ClassicalLaw
#print axioms TotalJets.classical_law
#print axioms TotalJets.DerivativeLaw
#print axioms TotalJets.derivative_law
#print axioms TotalJets.ColumnLaw
#print axioms TotalJets.column_law
#print axioms TotalJets.ExtensionLaw
#print axioms TotalJets.extension_law
#print axioms TotalJets.RecoveryLaw
#print axioms TotalJets.recovery_law
#print axioms TotalJets.Claim
#print axioms TotalJets.verified

end TotalJets
end
