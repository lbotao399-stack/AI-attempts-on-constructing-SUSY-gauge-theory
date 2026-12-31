import DerivativeFields.Leaves
import DerivativeFields.Survival
import DerivativeFields.Examples

/-! # Audited conclusions -/

noncomputable section
namespace DerivativeFields
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000

open Function GoT LatticeGap LatticeDag LatticeOpen
open LatticeDag.FieldNodes LatticeDag.BoundsSplit LatticeDag.Construct LatticeDag.NameList
open LatticeDag.OneMap

/-! Audited implications for the original SU(2) programme. The raw estimates remain hypotheses. -/

def Characterization : Prop :=
  ∀ (P : Programme) (O : Selection P.R → Moves) (Y : Ordered.Fields P) (G : Selection P.R → Points),
    LatticeOpen.Words P O Y G →
      ((∃ L hd, Goal P (install O L hd) Y) ↔ TestMinors P Y) ∧
      ((¬ ∃ L hd, Goal P (install O L hd) Y) ↔ Obstruction P Y) ∧
      (Equations P O Y ↔ UpperTests P Y) ∧
      ((∃ L hd, Goal P (install O L hd) Y ∧ ExactNull P (install O L hd) Y) ↔
        Counts P Y ∧ ExtraTests P Y)

theorem characterization : Characterization :=
  fun _ _ _ _ w => ⟨goal_minors w, obstruction w, equations_iff w, joint_iff w⟩

def LatticeBranch : Prop :=
  ∀ (P : Programme) (O : Selection P.R → Moves) (D : Notes P.tr) (X : LatticeGap.Xi.Auxiliary P)
    (n : FieldNodes.Names) (Y : Ordered.Fields P),
    SmallLattice P O D X n Y → Energy.Choice P.tr → Grid D → FieldNodes.ClosedLeaves →
    Counts P Y → ExtraTests P Y → Remaining P O n Y →
    ∃ L hd, let O' := install O L hd
      Goal P O' Y ∧ ExactNull P O' Y ∧
      ∃ G t, LatticeOpen.Theories P O' n Y G t ∧
        LatticeFacts P ⟨opsOf O', G⟩ ∧ Nodes (withLimit P t)

theorem lattice_branch : LatticeBranch :=
  fun _ _ _ _ _ _ => from_matrices

def ScheduleBranch : Prop :=
  ∀ (tr : Trajectory) (A : Submodule ℂ Fam), Data tr A →
    ∃ R : Renormalization tr, ∃ (L : Fin 4 → Module.End ℂ Label) (hd : ∀ μ, Raises (L μ)),
      Complete R A ∧ ∀ t, Uniform ⟨tr, R, t⟩ A L hd

theorem schedule_branch : ScheduleBranch := fun _ _ => one_schedule

def Prescribed : Prop :=
  ∀ (P : Programme) (A : Submodule ℂ Fam),
    Stable A → Windows P.tr A → Covariant P.R → (∀ V, fam P.R V ∈ A) → FixedTests P.R A →
      Complete P.R A ∧ ∃ L hd, Uniform P A L hd

theorem prescribed : Prescribed :=
  fun _ _ s w c a h => ⟨(fixed_iff s w c a).mp h, fixed_uniform s w c a h⟩

def Claim : Prop := Characterization ∧ LatticeBranch ∧ ScheduleBranch ∧ Prescribed

theorem verified : Claim := ⟨characterization, lattice_branch, schedule_branch, prescribed⟩

#print axioms DerivativeFields.Characterization
#print axioms DerivativeFields.characterization
#print axioms DerivativeFields.LatticeBranch
#print axioms DerivativeFields.lattice_branch
#print axioms DerivativeFields.ScheduleBranch
#print axioms DerivativeFields.schedule_branch
#print axioms DerivativeFields.Prescribed
#print axioms DerivativeFields.prescribed
#print axioms DerivativeFields.Claim
#print axioms DerivativeFields.verified

end DerivativeFields
end
