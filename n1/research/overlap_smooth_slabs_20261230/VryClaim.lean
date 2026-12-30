import TenClaim

/-!
# Two smooth stages with independent cube estimates and varying slab operators
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open scoped NNReal
open OsReflection CommonTime FieldReconstruction WordEstimate CommonReconstruction WordShift SlabTransfer
open SlabCoefficients SlabDensity SlabTrace InsertionEstimate
namespace MovingSlabs
variable {T : Theory}

variable {I : Type}

def together {ι : Type} [Fintype ι] (a : ι → SlabDensity.Pair I) : SlabDensity.Pair I :=
  ⟨∑ i, (a i).A,∑ i, (a i).D⟩

def ConverseClaim : Prop :=
  ∀ {T : Theory} {I : Type} {E : I → T.U.smooth} {G : I → I → ℂ},
    Gram E G → ∀ (a : SlabDensity.Pair I) (R : ℝ),
      Board G a R ↔ SlabFields.Reflected G a.A a.D ∧ 0 ≤ R ∧
        ∀ x, ‖(WordEstimate.read E (a.A x) : T.H)‖ ≤ R * ‖(WordEstimate.read E x : T.H)‖

def CubesClaim : Prop :=
  ∀ {T : Theory} {I ι : Type} [Fintype ι] {E : I → T.U.smooth} {G : I → I → ℂ},
    Gram E G → ∀ (a : ι → SlabDensity.Pair I) (R : ι → ℝ) (L : ℝ),
    (∀ i, Board G (a i) (R i)) → ∑ i, R i ≤ L → Board G (together a) L

def Weak (G : I → I → ℂ) (a : ℕ → SlabDensity.Pair I) : Prop :=
  ∀ j i, CauchySeq (fun n => form G (atom j) ((a n).A (atom i)))

def Changes (G : I → I → ℂ) (C : ℝ≥0 → I → I)
    (A : ℕ → I → I → ℂ) (D : ℝ) (n k j₀ : ℕ) : Prop :=
  ∃ (a b : ℕ → SlabDensity.Pair I) (h : ℕ → ℝ≥0),
    (∀ r, Board G (a r) (D * (width n : ℝ)⁻¹ ^ (k+j₀+1))) ∧
    (∀ r, Board G (b r) (D * (width n : ℝ)⁻¹ ^ k)) ∧ Weak G a ∧ Weak G b ∧
    (∀ r, 0 < h r) ∧ Tendsto (fun r => (h r : ℝ)) atTop (𝓝 0) ∧
    ∀ j i, ContactError (fun r => A r j i)
      (fun r => SlabDensity.density G C (a r) (b r) (width n) (h r) (j₀+3) j i)

def ChangingRates (G : I → I → ℂ) (C : ℝ≥0 → I → I) (Q : Contacts T I) : Prop :=
  ∀ V, ∃ (j k j₀ : ℕ) (D : ℝ), 0 ≤ D ∧ ∀ g n,
    Changes G C (fun r u v => Q r V g (C (SlabTransfer.step n) u) (C (SlabTransfer.step n) v))
      (D * gridMass j g) n k j₀

def ChangeClaim : Prop :=
  ∀ {T : Theory} (B : T.U.BorelCalculus) {I : Type} (C : ℝ≥0 → I → I)
    (E : I → T.U.smooth) (G : I → I → ℂ),
    Dense (Submodule.span ℂ (Set.range fun i => (E i : T.H)) : Set T.H) →
    ShiftedWords B C E → Retreat C → Gram E G →
    ∀ Q : Contacts T I, ChangingRates G C Q → ContactBound G C Q

#print axioms MovingSlabs.together
#print axioms MovingSlabs.ConverseClaim
#print axioms MovingSlabs.CubesClaim
#print axioms MovingSlabs.Weak
#print axioms MovingSlabs.Changes
#print axioms MovingSlabs.ChangingRates
#print axioms MovingSlabs.ChangeClaim
end MovingSlabs
