import FieldBasis.Selection

/-! # The conclusions and their hypotheses -/

noncomputable section
namespace FieldBasis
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
open TensorJets

/-! Simultaneous conclusions for fields, flux and the chosen theories -/

open LatticeGap.Xi (tests Word SepA partialT)
open LatticeDag.Xi LatticeDag.Ordered LatticeDag.FieldNodes
variable {P₀ : Programme} {A : Renormalization P₀.tr} {s : Selection P₀.R}
variable {C : Fin 4 → Label} {δ : Module.End ℂ Label}
variable {f g h : Test} {l u w : Word Label} {z : ℂ}

open Module
variable {d : ℕ} {U : Selection P₀.R → Test → ℂ}

open LatticeDag.NameList LatticeDag.Construct
variable {names : FieldNodes.Names} {T : Fin 2 → Module.End ℂ Label}

variable {τ : Module.End ℂ Label} {E : Euclid P₀}
open LatticeDag.Split LatticeDag.BoundsSplit
variable {O : Selection P₀.R → Moves} {H : Selection P₀.R → Points}
variable {Y : Ordered.Fields P₀} {notes : BoundsSplit.Notes P₀.tr}
variable {aux : LatticeGap.Xi.Auxiliary P₀} {t : Selection P₀.R → Mixture}


def BasisLaw : Prop :=
  (∃ q, Splits q) ∧ ∀ (q : ℕ → Module.End ℂ Label) (sp : Splits q),
    LinearIndependent ℂ (vector q) ∧
    (∀ n V, V ∈ Label.dim n ↔ ∀ a ∈ ((basis sp).repr V).support, degree a ≤ n) ∧
    ∀ μ V, (basis sp).repr (D μ V) = -((basis sp).repr V).embDomain (shift q μ)

theorem basis_law : BasisLaw :=
  ⟨splits_exist,fun _ sp => ⟨independent sp,coordinates sp,differentiate sp⟩⟩

def ExtensionLaw : Prop :=
  (∀ μ n V, D μ V ∈ Label.dim (n+2) ↔ V ∈ Label.dim n) ∧
  ∀ (q : ℕ → Module.End ℂ Label), Splits q → ∀ r (u : Assign q),
    (∃! L, Intertwines L ∧ overhead r L ∧ agreesOn L u) ↔ bounded r u

theorem extension_law : ExtensionLaw := ⟨strict_level,fun _ sp => universal sp⟩

def FluxLaw : Prop :=
  ∀ (P : Programme) (q : ℕ → Module.End ℂ Label), Splits q →
    ∀ (A : Renormalization P.tr) (C : Fin 4 → Label), Compatible A →
      ((∃ δ, acts A C δ) ↔ testsFor q A C) ∧
      ((∃ δ, acts A C δ ∧ Intertwines δ) ↔ testsFor q A C) ∧
      ∀ δ τ, FluxIsVariation P A C δ → FluxIsVariation P A C τ →
        ∀ s V, invisible A s (δ V - τ V)

theorem flux_law : FluxLaw :=
  fun _ _ sp _ _ a => ⟨ward_test sp a,commuting_test sp a,fun _ _ => same_insertions⟩

def LatticeLaw : Prop :=
  ∀ (P : Programme) (O : Selection P.R → Moves) (q : ℕ → Module.End ℂ Label),
    Splits q → ∀ (Y : Ordered.Fields P), Compatible Y.R →
      ∀ (B : BoundsSplit.Notes P.tr) (X : LatticeGap.Xi.Auxiliary P) (n : FieldNodes.Names),
        (∃ T, SmallLattice P O B X (installPair n T) Y) ↔
          Background P O B X n Y ∧ testsHalf q Y.R n

theorem lattice_law : LatticeLaw := fun _ _ _ sp _ a _ _ _ => lattice_iff sp a

def Consequences : Prop :=
  ∀ (P : Programme) (O : Selection P.R → Moves) (q : ℕ → Module.End ℂ Label),
    Splits q → ∀ (Y : Ordered.Fields P), Compatible Y.R →
      ∀ (B : BoundsSplit.Notes P.tr) (X : LatticeGap.Xi.Auxiliary P) (n : FieldNodes.Names),
        Background P O B X n Y → testsHalf q Y.R n →
        Energy.Choice P.tr → Grid B → FieldNodes.ClosedLeaves → Remaining P O n Y →
        ∃ T, SmallLattice P (useD O) B X (installPair n T) Y ∧
          (∀ α, Intertwines (T α) ∧ Intertwines ((installPair n T).δb α)) ∧
          Goal P (useD O) Y ∧ Realized P (useD O) Y ∧
          (ExactNull P (useD O) Y ↔ Counts P Y) ∧
          ∃ G t, LatticeOpen.Theories P (useD O) (installPair n T) Y G t ∧
            LatticeFacts P ⟨opsOf (useD O),G⟩ ∧ (Counts P Y → Nodes (withLimit P t))

theorem consequences : Consequences :=
  fun _ _ _ sp _ a _ _ _ => simultaneous_lattice sp a

def Claim : Prop :=
  BasisLaw ∧ ExtensionLaw ∧ FluxLaw ∧ LatticeLaw ∧ Consequences

theorem verified : Claim :=
  ⟨basis_law,extension_law,flux_law,lattice_law,consequences⟩

#print axioms FieldBasis.BasisLaw
#print axioms FieldBasis.basis_law
#print axioms FieldBasis.ExtensionLaw
#print axioms FieldBasis.extension_law
#print axioms FieldBasis.FluxLaw
#print axioms FieldBasis.flux_law
#print axioms FieldBasis.LatticeLaw
#print axioms FieldBasis.lattice_law
#print axioms FieldBasis.Consequences
#print axioms FieldBasis.consequences
#print axioms FieldBasis.Claim
#print axioms FieldBasis.verified

end FieldBasis
end
