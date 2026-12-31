import DerivativeFields.Operations
import DerivativeFields.Duality
import DerivativeFields.Determinants
import LatticeOpen.Leaves

/-! # The open derivative clause -/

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

section
variable {F : Fam} {i N : ℕ} {γ : List (Fin 4)}
variable {A : Submodule ℂ Fam} {B : ℕ → Submodule ℂ Fam}
open LatticeDag.Symmetry
variable {a b : Fin 4}
open OneChoice
variable {J : ℕ → Renormalization tr} {q : ℕ → Module.End ℂ Label}
variable {M : ℕ → Label →ₗ[ℂ] Fam}
open LatticeDag.Construct
variable {O : Selection P.R → Moves} {H : Selection P.R → Points} {Y : Ordered.Fields P}
open LatticeDag.BoundsSplit
variable {notes : Notes P.tr} {aux : LatticeGap.Xi.Auxiliary P}
variable {K : ℕ → Renormalization P.tr}
open LatticeDag.Split LatticeOpen
variable {names : FieldNodes.Names}

/-! The derivative field of CommonLeaves, with both quantifiers in their original order. -/

/-- Identical to the field on the common open leaves. -/
def Goal (P : Programme) (O : Selection P.R → Moves) (Y : Ordered.Fields P) : Prop :=
  ∀ G, LatticeOpen.Words P O Y G → FieldNodes.Derivatives P ⟨opsOf O, G⟩

theorem goal_of_rule (h : Rule P O Y.R) : Goal P O Y :=
  fun _ w => (rule_iff w.smooth w.words (fun _ => rfl)).mp h

theorem goal_iff (w : LatticeOpen.Words P O Y H) :
    Goal P O Y ↔ Rule P O Y.R :=
  ⟨fun d => (rule_iff w.smooth w.words (fun _ => rfl)).mpr (d H w), goal_of_rule⟩

theorem same_words (O' : Selection P.R → Moves) (w : LatticeOpen.Words P O Y H) :
    LatticeOpen.Words P O' Y H := ⟨w.words, w.smooth⟩

/-- The change is made once for all possible smooth realizations. -/
theorem goal_fits (w : LatticeOpen.Words P O Y H) :
    (∃ L hd, Goal P (install O L hd) Y) ↔ Fits P Y.R := by
  rw [install_iff O w.smooth w.words]
  exact exists_congr fun L => exists_congr fun hd => goal_iff (same_words (install O L hd) w)

theorem goal_relations (w : LatticeOpen.Words P O Y H) :
    (∃ L hd, Goal P (install O L hd) Y) ↔
      ∀ s : Selection P.R, ∀ μ, Preserves Y.R s μ := by
  rw [goal_fits w]
  exact forall_congr' fun s => forall_congr' fun μ => (preserves_iff (w.smooth s) w.words μ).symm

def TestMinors (P : Programme) (Y : Ordered.Fields P) : Prop :=
  ∀ (s : Selection P.R) μ n a, Panels (columns Y.R s n) (want Y.R s μ (testLabel n a))

theorem goal_minors (w : LatticeOpen.Words P O Y H) :
    (∃ L hd, Goal P (install O L hd) Y) ↔ TestMinors P Y := by
  rw [goal_fits w]
  refine forall_congr' fun s => forall_congr' fun μ => ?_
  rw [finite_basis_iff (w.smooth s) w.words]
  exact forall_congr' fun n => forall_congr' fun a =>
    (panels_iff (column_tiny (w.smooth s) w.words n)
      (want_tiny (w.smooth s) w.words μ (testLabel n a))).symm

/-! The lattice construction and its hypotheses survive retuning. -/

theorem same_lattice (l : SmallLattice P O notes aux names Y)
    (L : Selection P.R → Fin 4 → Module.End ℂ Label) (hd : ∀ s μ, Raises (L s μ)) :
    SmallLattice P (install O L hd) notes aux names Y :=
  ⟨l.renorm, l.list, l.translation, l.contact, l.filled, l.reflection, l.many,
    l.mass, l.seam, l.mesh, l.rotation, l.kernel, l.flux, l.ward, l.pair, l.periodic, l.shift⟩

/-- These are the inputs to the repository's construction of the smooth point functions.
No hypothesis from the construction of a limit theory is used. -/
theorem realized (l : SmallLattice P O notes aux names Y) (ch : Energy.Choice P.tr)
    (g : Grid notes) : ∃ H, LatticeOpen.Words P O Y H := by
  obtain ⟨G, hw, sm, -⟩ := LatticeDag.functions ch g l
  exact ⟨G, hw, sm⟩

theorem before_limits (l : SmallLattice P O notes aux names Y) (ch : Energy.Choice P.tr)
    (g : Grid notes) :
    TestMinors P Y ↔ ∃ L hd, SmallLattice P (install O L hd) notes aux names Y ∧
      Goal P (install O L hd) Y := by
  obtain ⟨H,w⟩ := realized l ch g
  rw [← goal_minors w]
  exact exists_congr fun L => exists_congr fun hd =>
    ⟨fun h => ⟨same_lattice l L hd, h⟩, fun h => h.2⟩

theorem sufficient (O : Selection P.R → Moves) (h : TestMinors P Y) :
    ∃ L hd, Goal P (install O L hd) Y := by
  by_cases e : ∃ H, LatticeOpen.Words P O Y H
  · obtain ⟨_,w⟩ := e
    exact (goal_minors w).mpr h
  refine ⟨fun s => (O s).der, fun s => (O s).der_dim, fun H w => ?_⟩
  exact (e ⟨H, same_words O w⟩).elim

/-! The other point hypotheses can be supplied on the original operations. -/

/-- The two other inputs to SmallPoints. -/
structure OtherPoints (P : Programme) (O : Selection P.R → Moves)
    (H : Selection P.R → Points) (names : FieldNodes.Names) : Prop where
  labels : Energy.Choice P.tr → Energy.BoxFlux P names →
    RotationsOnLabels (P := P) ⟨opsOf O, H⟩
  chess : Chessboard P ⟨opsOf O, H⟩

theorem unchanged (w : LatticeOpen.Words P O Y H)
    (h : OtherPoints P O H names)
    {L : Selection P.R → Fin 4 → Module.End ℂ Label} {hd : ∀ s μ, Raises (L s μ)}
    (g : Goal P (install O L hd) Y) :
    SmallPoints P ⟨opsOf (install O L hd), H⟩ names := by
  refine ⟨fun ch b => ?_, g H (same_words _ w), ?_⟩
  · exact ⟨(h.labels ch b).full_turn, (h.labels ch b).reflected⟩
  intro z d a b c f t r m s
  refine h.chess z d a b c (fun u => ?_) t (fun u => ?_) m s
  · exact ⟨(f u).empty, (f u).smooth, (f u).kernel, (f u).even, (f u).odd⟩
  · exact ⟨(r u).positive, (r u).real, (r u).bounded, (r u).null_star, (r u).star_star⟩

theorem points_from_minors (l : SmallLattice P O notes aux names Y)
    (h : TestMinors P Y) :
    ∃ L hd, SmallLattice P (install O L hd) notes aux names Y ∧
      ∀ G, LatticeOpen.Words P O Y G → OtherPoints P O G names →
        SmallPoints P ⟨opsOf (install O L hd), G⟩ names := by
  obtain ⟨L, hd, h'⟩ := sufficient O h
  exact ⟨L, hd, same_lattice l L hd, fun _ w r => unchanged w r h'⟩

end

section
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
open Module

/-! A negative certificate for existence, not only failure of a chosen candidate. -/

/-- One input basis element and one dual relation on a short list of raw probes. -/
def Obstruction (P : Programme) (Y : Ordered.Fields P) : Prop :=
  ∃ s : Selection P.R, ∃ μ n a, Rejects (finrank ℂ (Label.dim (n+2)))
    (columns Y.R s n) (want Y.R s μ (testLabel n a))

theorem obstruction (w : LatticeOpen.Words P O Y H) :
    (¬ ∃ L hd, Goal P (install O L hd) Y) ↔ Obstruction P Y := by
  rw [goal_fits w]
  unfold Fits Obstruction
  simp_rw [not_forall]
  refine exists_congr fun s => exists_congr fun μ => ?_
  simp_rw [finite_basis_iff (w.smooth s) w.words μ, not_forall]
  exact exists_congr fun n => exists_congr fun a =>
    (rejects_iff (column_tiny (w.smooth s) w.words n)
      (want_tiny (w.smooth s) w.words μ (testLabel n a)) size_le).symm

theorem common_rows (w : LatticeOpen.Words P O Y H) (s : Selection P.R) (n : ℕ) :
    ∃ (u : Fin (rankAt (G := H s) (w.smooth s) n) → Probe)
      (x : Fin (rankAt (G := H s) (w.smooth s) n) → Label.dim (n+2)),
      Injective u ∧ (∀ j k, Tiny fun i N =>
        columns Y.R s n (u j) (x k) i N - if j = k then 1 else 0) ∧
      ∀ μ V, Predicts (columns Y.R s n) (want Y.R s μ V) u x ↔
        FiniteFit (columns Y.R s n) (want Y.R s μ V) := by
  obtain ⟨u,x,a⟩ := anchor_exists (restrictRow (G := H s) (w.smooth s) n)
  refine ⟨u,x,a.inj,fun j k => ?_, fun μ V => predicts_iff
    (column_tiny (w.smooth s) w.words n) (want_tiny (w.smooth s) w.words μ V) a⟩
  rw [← a.unit]
  exact column_tiny (w.smooth s) w.words n (u j) (x k)

end

#print axioms DerivativeFields.Goal
#print axioms DerivativeFields.goal_of_rule
#print axioms DerivativeFields.goal_iff
#print axioms DerivativeFields.same_words
#print axioms DerivativeFields.goal_fits
#print axioms DerivativeFields.goal_relations
#print axioms DerivativeFields.TestMinors
#print axioms DerivativeFields.goal_minors
#print axioms DerivativeFields.same_lattice
#print axioms DerivativeFields.realized
#print axioms DerivativeFields.before_limits
#print axioms DerivativeFields.sufficient
#print axioms DerivativeFields.OtherPoints
#print axioms DerivativeFields.unchanged
#print axioms DerivativeFields.points_from_minors
#print axioms DerivativeFields.Obstruction
#print axioms DerivativeFields.obstruction
#print axioms DerivativeFields.common_rows

end DerivativeFields
end
