import VaClaim

/-! Countable compact field words and separability of the underlying GoT space. -/
noncomputable section
open Set Filter Topology TopologicalSpace
open scoped ContDiff SchwartzMap InnerProductSpace
open GoT GoT.Theory SpacetimeMixing MixedVacuum SectorValue
namespace SectorSeparable

def TestsClaim : Prop :=
  SecondCountableTopology Test ∧ ∃ d : Set Test, d.Countable ∧
    (∀ f ∈ d, HasCompactSupport f) ∧ ∀ f : Test, HasCompactSupport f → f ∈ closure d

def vectors (T : Theory) (s : Set T.L) (d : Set Test) (k : ℕ) : Set T.H :=
  Set.range fun l : List (s × d) =>
    (T.U.energy k (word T (l.map fun p => (p.1.val,p.2.val)) T.Ω) : T.H)

/-- One countable family works at every prescribed energy order. -/
def WordsClaim : Prop :=
  ∀ {T : Theory}, EnergyBound T → (∀ n, FiniteDimensional ℂ (T.dim n)) →
    (∀ V, ∃ n, V ∈ T.dim n) →
    ∃ (s : Set T.L) (d : Set Test), s.Countable ∧ d.Countable ∧
      Submodule.span ℂ s = ⊤ ∧ (∀ f ∈ d, HasCompactSupport f) ∧
      ∀ k, (vectors T s d k).Countable ∧
        ∀ v ∈ T.localVectors, (T.U.energy k v : T.H) ∈
          (Submodule.span ℂ (vectors T s d k)).topologicalClosure

def TotalClaim : Prop :=
  ∀ {T : Theory}, LocalCore.Total T.U T.localVectors → EnergyBound T →
    (∀ n, FiniteDimensional ℂ (T.dim n)) → (∀ V, ∃ n, V ∈ T.dim n) →
    SeparableSpace T.H

def HilbertClaim : Prop :=
  ∀ {T : Theory}, Seed T → EnergyBound T →
    (∀ n, FiniteDimensional ℂ (T.dim n)) → (∀ V, ∃ n, V ∈ T.dim n) →
    SeparableSpace T.H

#print axioms SectorSeparable.TestsClaim
#print axioms SectorSeparable.vectors
#print axioms SectorSeparable.WordsClaim
#print axioms SectorSeparable.TotalClaim
#print axioms SectorSeparable.HilbertClaim
end SectorSeparable
