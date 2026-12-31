import TensorJets.Lattice

/-! # Five statements for the entire smooth SU(2) label space -/

noncomputable section
namespace TensorJets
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
open LatticeDag LatticeDag.OneMap DerivativeFields TotalJets
variable {tr : Trajectory} {R : Renormalization tr} {F : Fam} {γ : List (Fin 4)}
variable {V W : Label} {i N : ℕ} {m k : ℕ}
variable {q : ℕ → Module.End ℂ Label} {J : ℕ → Renormalization tr}
variable {b : Raw →ₗ[ℂ] Label}
open LatticeDag.Construct LatticeDag.BoundsSplit LatticeDag.NameList
open LatticeDag.FieldNodes
open LatticeDag.Split hiding Fam
variable {P₀ : Programme} {Y : Ordered.Fields P₀} {O : Selection P₀.R → Moves}
variable {G : Selection P₀.R → Points}
variable {notes : Notes P₀.tr} {aux : LatticeGap.Xi.Auxiliary P₀}
variable {names : FieldNodes.Names}

/-! Unconditional exactness, extension and coefficient recovery on all classical labels. -/

def RelationLaw : Prop :=
  Syzygies ∧ GaugeRelations ∧ ∀ n, relations n = generated n ∧ defect n = 0

theorem relation_law : RelationLaw :=
  ⟨syzygies,pure_relations,fun n => ⟨relations_equal n,defect_vanish n⟩⟩

def PrescriptionLaw : Prop :=
  (∃ q, Aligned q) ∧
  ∀ (tr : Trajectory) (q : ℕ → Module.End ℂ Label), Splits q →
    (∀ T : Samples q, (∃! R : Renormalization tr, Fulfils T R) ↔ LocalData tr T) ∧
    ∀ J : ℕ → Renormalization tr, Seeds J →
      ∃! R, Compatible R ∧ OneMap.Covariant R ∧ Matches q J R

theorem prescription_law : PrescriptionLaw :=
  ⟨aligned_exists,fun tr _ sp => ⟨solve_iff sp tr,fun _ => complete_seeds sp⟩⟩

def ScheduleLaw : Prop :=
  ∀ (P : Programme) (q : ℕ → Module.End ℂ Label), Splits q →
    ∀ T : Samples q, LocalData P.tr T →
      ∃! R : Renormalization P.tr, Fulfils T R ∧ Works P R

theorem schedule_law : ScheduleLaw := fun P _ sp _ => simultaneous P sp

def FaithfulLaw : Prop :=
  ∃ q, Aligned q ∧ ∃ b, Represents b ∧ ∀ tr : Trajectory,
    ∃ R : Renormalization tr, Normalized q R ∧
      (∀ i N, Injective (R.ren i N)) ∧ (∀ i N V, decode b (fam R V i N) = V) ∧
      ∀ t, Works ⟨tr,R,t⟩ R

theorem faithful_law : FaithfulLaw := by
  obtain ⟨q,sp⟩ := aligned_exists
  obtain ⟨b,r⟩ := retraction
  refine ⟨q,sp,b,r,fun tr => ?_⟩
  obtain ⟨R,h⟩ := normalize tr sp.1
  exact ⟨R,h,h.injective sp.1,h.recover sp.1 r,fun _ => works _ h.compatible⟩

def ThresholdLaw : Prop :=
  ∀ (P : Programme) (O : Selection P.R → Moves) (Y : Ordered.Fields P),
    Compatible Y.R →
    let O' := canonical P O
    Goal P O' Y ∧ TestMinors P Y ∧ (UpperTests P Y → ExtraTests P Y) ∧
    (∀ G, LatticeOpen.Words P O Y G →
      (Equations P O' Y ↔ UpperTests P Y) ∧ (ExactNull P O' Y ↔ Counts P Y)) ∧
    ∀ (B : Notes P.tr) (A : LatticeGap.Xi.Auxiliary P) (n : FieldNodes.Names),
      SmallLattice P O B A n Y → Energy.Choice P.tr → Grid B → FieldNodes.ClosedLeaves →
      Counts P Y → Remaining P O n Y →
      ∃ G t, LatticeOpen.Theories P O' n Y G t ∧
        LatticeFacts P ⟨opsOf O', G⟩ ∧ Nodes (withLimit P t)

theorem threshold_law : ThresholdLaw := by
  intro P O Y h
  refine ⟨canonical_goal O h,no_borders h,no_extra h,fun _ w => ?_,
    fun _ _ _ l ch g c a r => (rank_only l ch g c a h r).2.2⟩
  exact ⟨equations_iff (same_words _ w),exact_iff (same_words _ w)⟩

def Claim : Prop :=
  RelationLaw ∧ PrescriptionLaw ∧ ScheduleLaw ∧ FaithfulLaw ∧ ThresholdLaw

theorem verified : Claim :=
  ⟨relation_law,prescription_law,schedule_law,faithful_law,threshold_law⟩

#print axioms TensorJets.RelationLaw
#print axioms TensorJets.relation_law
#print axioms TensorJets.PrescriptionLaw
#print axioms TensorJets.prescription_law
#print axioms TensorJets.ScheduleLaw
#print axioms TensorJets.schedule_law
#print axioms TensorJets.FaithfulLaw
#print axioms TensorJets.faithful_law
#print axioms TensorJets.ThresholdLaw
#print axioms TensorJets.threshold_law
#print axioms TensorJets.Claim
#print axioms TensorJets.verified

end TensorJets
end
