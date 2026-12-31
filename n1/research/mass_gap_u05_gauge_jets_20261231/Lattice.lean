import TensorJets.Borders

/-! # Field prescriptions and reconstruction at the original lattice -/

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

/-! The derivative leaf and the residual rank questions for the actual programme. -/

/-- Keep the supplied rotations, prescribe a single derivative action before all selections. -/
def canonical (P : Programme) (O : Selection P.R → Moves) : Selection P.R → Moves :=
  install O (fun _ => D) (fun _ => D_level)

theorem canonical_rotation (s : Selection P₀.R) :
    (canonical P₀ O s).rot = (O s).rot := rfl

theorem canonical_derivative (s : Selection P₀.R) :
    (canonical P₀ O s).der = D := rfl

theorem canonical_goal (O : Selection P₀.R → Moves) (h : Compatible Y.R) :
    Goal P₀ (canonical P₀ O) Y := h.goal O

theorem exact_criterion (w : LatticeOpen.Words P₀ O Y G) (h : Compatible Y.R) :
    Goal P₀ (canonical P₀ O) Y ∧ ExactNull P₀ (canonical P₀ O) Y ↔ Counts P₀ Y :=
  ⟨fun a => (exact_iff (same_words _ w)).mp a.2,
    fun a => ⟨canonical_goal O h,exact_of_counts _ a⟩⟩

theorem upper_criterion (w : LatticeOpen.Words P₀ O Y G) (h : Compatible Y.R) :
    Goal P₀ (canonical P₀ O) Y ∧ Equations P₀ (canonical P₀ O) Y ↔ UpperTests P₀ Y :=
  ⟨fun a => (equations_iff (same_words _ w)).mp a.2,
    fun a => ⟨canonical_goal O h,(equations_iff (same_words _ w)).mpr a⟩⟩

theorem rank_only (l : SmallLattice P₀ O notes aux names Y)
    (ch : Energy.Choice P₀.tr) (g : Grid notes) (c : FieldNodes.ClosedLeaves)
    (a : Counts P₀ Y) (h : Compatible Y.R) (r : Remaining P₀ O names Y) :
    let O' := canonical P₀ O
    Goal P₀ O' Y ∧ ExactNull P₀ O' Y ∧
      ∃ G t, LatticeOpen.Theories P₀ O' names Y G t ∧
        LatticeFacts P₀ ⟨opsOf O', G⟩ ∧ Nodes (withLimit P₀ t) := by
  have k := same_lattice l (fun _ => D) (fun _ => D_level)
  have d := canonical_goal O h
  have z := exact_of_counts (canonical P₀ O) a
  obtain ⟨G,sw,sm,m⟩ := LatticeDag.functions ch g k
  have w : LatticeOpen.Words P₀ (canonical P₀ O) Y G := ⟨sw,sm⟩
  have v := same_words O w
  have sp := unchanged v (r G v) d
  have f := m sp
  obtain ⟨t,hc,hn,hs⟩ := LatticeDag.limits ch c g k sw sp f
  have th : LatticeOpen.Theories P₀ (canonical P₀ O) names Y G t := ⟨w,hc,hn,hs⟩
  exact ⟨d,z,G,t,th,f,lift_nodes f c z th⟩

/-! A single ordered prescription before any limiting theory or choice of a subsequence. -/

/-- Independently calibrated choices at the two masses, leaving both scalar slots free. -/
def prepare (P : Programme) (R R₀ : Renormalization P.tr)
    (z z₀ : ℕ → ℕ → Label → Test → ℂ) : Ordered.Fields P :=
  ⟨R,z,R₀,z₀⟩

def Works (P : Programme) (R : Renormalization P.tr) : Prop :=
  ∀ (R₀ : Renormalization P.tr) (z z₀ : ℕ → ℕ → Label → Test → ℂ),
    let Y := prepare P R R₀ z z₀
    TestMinors P Y ∧ (UpperTests P Y → ExtraTests P Y) ∧
      ∀ O, Goal P (canonical P O) Y

theorem works (P : Programme) {R : Renormalization P.tr} (h : Compatible R) :
    Works P R := fun R₀ z z₀ => by
  let Y := prepare P R R₀ z z₀
  have e : Compatible Y.R := h
  exact ⟨no_borders e,no_extra e,fun O => canonical_goal O e⟩

theorem simultaneous (P : Programme) (sp : Splits q) {T : Samples q}
    (d : LocalData P.tr T) :
    ∃! R : Renormalization P.tr, Fulfils T R ∧ Works P R := by
  obtain ⟨R,h,u⟩ := solve sp d
  exact ⟨R,⟨h,works P h.1⟩,fun _ a => u _ a.1⟩

theorem calibrated (P : Programme) (sp : Splits q) {T T₀ : Samples q}
    (a : LocalData P.tr T) (b : LocalData P.tr T₀) :
    ∃ R R₀ : Renormalization P.tr, Fulfils T R ∧ Fulfils T₀ R₀ ∧
      Works P R ∧ Works P R₀ := by
  obtain ⟨R,⟨h,c⟩,_⟩ := simultaneous P sp a
  obtain ⟨R₀,⟨e,d⟩,_⟩ := simultaneous P sp b
  exact ⟨R,R₀,h,e,c,d⟩

theorem faithful (P : Programme) (sp : Splits q) (r : Represents b) :
    ∃ R : Renormalization P.tr, Normalized q R ∧ Works P R ∧
      (∀ i N, Injective (R.ren i N)) ∧ ∀ i N V, decode b (fam R V i N) = V := by
  obtain ⟨R,h⟩ := normalize P.tr sp
  exact ⟨R,h,works P h.compatible,h.injective sp,h.recover sp r⟩

#print axioms TensorJets.canonical
#print axioms TensorJets.canonical_rotation
#print axioms TensorJets.canonical_derivative
#print axioms TensorJets.canonical_goal
#print axioms TensorJets.exact_criterion
#print axioms TensorJets.upper_criterion
#print axioms TensorJets.rank_only
#print axioms TensorJets.prepare
#print axioms TensorJets.Works
#print axioms TensorJets.works
#print axioms TensorJets.simultaneous
#print axioms TensorJets.calibrated
#print axioms TensorJets.faithful

end TensorJets
end
