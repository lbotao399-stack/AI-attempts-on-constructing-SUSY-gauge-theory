import DerivativeFields.ColumnRank
import DerivativeFields.Sectors

/-! # The reconstructed field nodes -/

noncomputable section
namespace DerivativeFields
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000

open Filter Topology Function MeasureTheory GoT LatticeGap
open LatticeDag LatticeDag.FieldNodes LatticeDag.Ordered LatticeDag.OneMap
variable {tr : Trajectory} {R : Renormalization tr} {k n : ℕ} {μ : Fin 4}
variable {G : Points} {o : Ops} {V : Label}
open scoped ContDiff
open LatticeGap.Xi LatticeDag.Xi
variable {f : Fin k → Test} {x : Fin k → E4} {j : Fin k}
variable {P : Programme} {E : Euclid P} {R' : Renormalization P.tr}
variable {s : Selection P.R} {D : Module.End ℂ Label}
open XuGap.ActualFiniteSU2OverlapU01
variable {F : OneMap.Fam} {i N : ℕ} {γ : List (Fin 4)}
variable {A : Submodule ℂ OneMap.Fam} {B : ℕ → Submodule ℂ OneMap.Fam}
open LatticeDag.Symmetry
variable {a b : Fin 4}
open OneChoice
variable {J : ℕ → Renormalization tr} {q : ℕ → Module.End ℂ Label}
variable {M : ℕ → Label →ₗ[ℂ] OneMap.Fam}
open LatticeDag.Construct
variable {O : Selection P.R → Moves} {H : Selection P.R → Points} {Y : Ordered.Fields P}
open LatticeDag.BoundsSplit
variable {notes : Notes P.tr} {aux : LatticeGap.Xi.Auxiliary P}
variable {K : ℕ → Renormalization P.tr}
open LatticeOpen
open LatticeDag.Split hiding Fam
variable {names : FieldNodes.Names}
open Module LatticeDag.NameList
variable {t : Selection P.R → Mixture}

/-! The field nodes, including the equality of the two null counts on the chosen mixture. -/

structure Nodes (P : Programme) : Prop where
  tie : P.Tie
  nulls : P.NullFields
  exact_count : ∀ s n, finrank ℂ ↥(LinearMap.ker (P.limit s).read ⊓ Label.dim n) =
    finrank ℂ ↥(freeNull ⊓ Label.dim n)
  operators : P.FieldOperators
  locality : P.GradedLocality
  lorentz : P.LorentzRestored
  in_sectors : Detected P → P.FieldsInSectors

theorem from_facts (l : LatticeFacts P E) (c : FieldNodes.ClosedLeaves) (ch : Chosen P E)
    (e : ∀ s n, finrank ℂ ↥(freeNull ⊓ Label.dim n) =
      finrank ℂ ↥(FieldNodes.null (E.G s) ⊓ Label.dim n)) : Nodes P := by
  have k (s : Selection P.R) (n : ℕ) :
      finrank ℂ ↥(LinearMap.ker (P.limit s).read ⊓ Label.dim n) =
        finrank ℂ ↥(freeNull ⊓ Label.dim n) := by
    rw [(built l c ch s).ker, e]
  exact ⟨tie_of_leaves l c ch, fun s n => (k s n).le, k,
    fieldOperators_of_leaves l c ch, gradedLocality_of_leaves l c ch,
    lorentzRestored_of_leaves l c ch, sectors l c ch (fun s n => (e s n).le)⟩

theorem lift_nodes (l : LatticeFacts P ⟨opsOf O, H⟩) (c : FieldNodes.ClosedLeaves)
    (e : ExactNull P O Y) (a : LatticeOpen.Theories P O names Y H t) :
    Nodes (withLimit P t) :=
  from_facts (P := withLimit P t) (E := ⟨opsOf O, H⟩)
    ⟨l.points, l.trans, l.rot, l.der, l.refl, l.bound⟩ c a.chosen (e _ a.toWords)

/-! Construction of the field nodes from the raw matrices and the other point estimates. -/

def Remaining (P : Programme) (O : Selection P.R → Moves)
    (names : FieldNodes.Names) (Y : Ordered.Fields P) : Prop :=
  ∀ H, LatticeOpen.Words P O Y H → OtherPoints P O H names

/-- Choose the operations first. There is no hypothesis about the particular
functions that the lattice construction will return. -/
theorem from_matrices (l : SmallLattice P O notes aux names Y)
    (ch : Energy.Choice P.tr) (g : Grid notes) (c : FieldNodes.ClosedLeaves)
    (a : Counts P Y) (e : ExtraTests P Y) (r : Remaining P O names Y) :
    ∃ L hd, let O' := install O L hd
      Goal P O' Y ∧ ExactNull P O' Y ∧
      ∃ G t, LatticeOpen.Theories P O' names Y G t ∧
        LatticeFacts P ⟨opsOf O', G⟩ ∧ Nodes (withLimit P t) := by
  obtain ⟨L,hd,k,d,z⟩ := (joint_before l ch g).mpr ⟨a,e⟩
  obtain ⟨G,sw,sm,h⟩ := LatticeDag.functions ch g k
  have w : LatticeOpen.Words P (install O L hd) Y G := ⟨sw,sm⟩
  have v := same_words O w
  have sp := unchanged v (r G v) d
  have f := h sp
  obtain ⟨t,hc,hn,hs⟩ := LatticeDag.limits ch c g k sw sp f
  have th : LatticeOpen.Theories P (install O L hd) names Y G t := ⟨w,hc,hn,hs⟩
  exact ⟨L, hd, d, z, G, t, th, f, lift_nodes f c z th⟩

#print axioms DerivativeFields.Nodes
#print axioms DerivativeFields.from_facts
#print axioms DerivativeFields.lift_nodes
#print axioms DerivativeFields.Remaining
#print axioms DerivativeFields.from_matrices

end DerivativeFields
end
