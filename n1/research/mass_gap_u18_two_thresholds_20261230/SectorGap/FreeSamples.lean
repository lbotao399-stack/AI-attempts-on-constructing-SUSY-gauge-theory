import SectorGap.FiniteRank
import SectorGap.JetData
import LatticeDag.FieldNodes
import LatticeDag.Split.Ring.FreeModel

/-!
# Testing the field-equation count on smooth free solutions alone

The current construction already asks for a short-distance frame. At
one scale, the frame fixes the number of labels left in each mixture.
This turns FieldEquations into a rank inequality for two fixed free
models. The samples are smooth solutions in the original definition of
freeNull, with the original nonlinear covariant derivatives.
-/

noncomputable section
open GoT LatticeGap Module LatticeDag LatticeDag.FieldNodes
open LatticeDag.RingSplit LatticeDag.RingSplit.FreeModel

namespace SectorGap.FreeSamples

abbrev Source := {Φ : LatticeGap.Smooth // Φ.Free}

def zero (n : ℕ) (Φ : Source) : Submodule ℂ (Label.dim n) :=
  (LinearMap.ker (Φ.1.eval ∘ₗ labels.subtype)).comap (Label.dim n).subtype

/-- No trajectory, label renormalization, selection or limiting
correlation occurs in this condition. A different set is allowed at
each dimension. -/
def Samples : Prop := ∀ n, FiniteRank.Tests (zero n) (dimF n)

def Lift : Prop :=
  ∀ n, ∃ L : Low n →ₗ[ℂ] polyDim n,
    ∀ V, (∀ Φ : Source, Φ.1.value (L V) = 0) → V = 0

/-- One can test the proposed lift entirely on explicit finite sums.
Only algebraic data occur in the quantifier over the tests. -/
def PolynomialTest : Prop :=
  ∀ n, ∃ L : Low n →ₗ[ℂ] polyDim n,
    ∀ V, (∀ z : Jet.Data, z.fields.value (L V) = 0) → V = 0

def FinitePolynomials : Prop :=
  ∀ n, ∃ (L : Low n →ₗ[ℂ] polyDim n) (s : Finset Jet.Data), s.card ≤ dimF n ∧
    ∀ V, (∀ z ∈ s, z.fields.value (L V) = 0) → V = 0

theorem finite_polynomials : PolynomialTest ↔ FinitePolynomials := by
  constructor
  · intro h n
    obtain ⟨L,g⟩ := h n
    let tests := fun z : Jet.Data =>
      LinearMap.ker (z.fields.value.toLinearMap ∘ₗ (polyDim n).subtype ∘ₗ L)
    exact ⟨L,FiniteRank.finite_detect tests g⟩
  · intro h n
    obtain ⟨L,s,_,t⟩ := h n
    exact ⟨L,fun V e => t V fun z _ => e z⟩

theorem lift_of_polynomial (h : PolynomialTest) : Lift := by
  intro n
  obtain ⟨L,t⟩ := h n
  exact ⟨L,fun V e => t V fun z => e ⟨z.fields,z.free⟩⟩

theorem lift_mem (n : ℕ) (x : polyDim n) :
    classicalZero.mkQ (x : Raw) ∈ labelsUpTo n := ⟨x,x.2,rfl⟩

def represent (n : ℕ) : polyDim n →ₗ[ℂ] Label.dim n :=
  let f := classicalZero.mkQ ∘ₗ (polyDim n).subtype
  let g := f.codRestrict labels (fun x => (le_iSup labelsUpTo n) (lift_mem n x))
  g.codRestrict (Label.dim n) (fun x => lift_mem n x)

/-- The lift of the free-jet argument may be checked before the
classical quotient. Only the original nonlinear evaluation occurs. -/
theorem of_lift (u : Lift) : Samples := by
  intro n
  obtain ⟨L,t⟩ := u n
  exact FiniteRank.of_lift (zero n) (represent n ∘ₗ L) fun V h => t V fun Φ => h Φ

theorem represent_onto (n : ℕ) : Function.Surjective (represent n) := by
  intro x
  obtain ⟨y,hy,h⟩ := x.property
  exact ⟨⟨y,hy⟩,Subtype.ext (Subtype.ext h)⟩

theorem lift_iff : Lift ↔ Samples := by
  refine ⟨of_lift,fun u n => ?_⟩
  obtain ⟨L,g⟩ := FiniteRank.lift_of_tests (zero n) (Low n) (u n)
  obtain ⟨R,hR⟩ := (represent n).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (represent_onto n))
  refine ⟨R ∘ₗ L,fun V e => g V fun Φ => ?_⟩
  have h : represent n (R (L V)) = L V := DFunLike.congr_fun hR (L V)
  rw [← h]
  exact e Φ

/-- Literal criterion from guoshaoyang-pku, #2105, RnkClaim.lean.
The independent proof there works with the exact free ranks. Here
we use only a lower bound on the number of independent readings. -/
def FreeIndependent : Prop :=
  ∀ n : ℕ, ∃ F : freeM.X n →ₗ[ℂ] Label.dim n,
    ∀ u, (F u : Label) ∈ freeNull → u = 0

theorem independent_iff : FreeIndependent ↔ Samples := by
  have size (n : ℕ) : finrank ℂ (freeM.X n) = dimF n := by
    simp [Free.X,freeM]
  constructor
  · intro a n
    obtain ⟨L,b⟩ := a n
    rw [← size]
    exact FiniteRank.of_lift (zero n) L fun u h => b u ((Submodule.mem_iInf _).mpr h)
  · intro a n
    obtain ⟨L,b⟩ := FiniteRank.lift_of_tests (zero n) (freeM.X n) (by rw [size]; exact a n)
    refine ⟨L,fun u h => b u ?_⟩
    unfold freeNull at h
    exact fun Φ => (Submodule.mem_iInf _).mp h Φ

def Bound : Prop := ∀ n,
  dimF n + finrank ℂ ↥(freeNull ⊓ Label.dim n) ≤ finrank ℂ (Label.dim n)

theorem bound_iff : Samples ↔ Bound := by
  apply forall_congr'
  intro n
  rw [FiniteRank.exact_test,← finrank_comap_subtype,freeNull,Submodule.comap_iInf]
  rfl

variable {P : Programme} {E : Euclid P} {s : Selection P.R}

theorem at_frame (b : Built s.S (E.G s) (E.o s) (P.limit s))
    (f : Frame freeM (P.limit s).T) (n : ℕ) :
    dimF n + finrank ℂ ↥(null (E.G s) ⊓ Label.dim n) = finrank ℂ (Label.dim n) := by
  rw [← b.ker,← finrank_comap_subtype]
  exact FiniteRank.count (Label.dim n) (P.limit s).read (b.dim n) (f.J n 0)

theorem at_selection (l : LatticeFacts P E) (c : ClosedLeaves) (ch : Chosen P E)
    (e : P.VacuumEnergyZero) (fr : ShortDistanceFrame freeM P) (s : Selection P.R) :
    Samples ↔ ∀ n,
      finrank ℂ ↥(freeNull ⊓ Label.dim n) ≤ finrank ℂ ↥(null (E.G s) ⊓ Label.dim n) := by
  obtain ⟨f,_⟩ := fr s (e s) (lorentzRestored_of_leaves l c ch s (e s)).1
  rw [bound_iff]
  apply forall_congr'
  intro n
  rw [← at_frame (built l c ch s) f n,Nat.add_le_add_iff_left]

/-- Transfer the free comparison to all selections. -/
theorem equations (l : LatticeFacts P E) (c : ClosedLeaves) (ch : Chosen P E)
    (e : P.VacuumEnergyZero) (fr : ShortDistanceFrame freeM P) (u : Samples) :
    FieldEquations P E :=
  fun s => (at_selection l c ch e fr s).mp u

/-- Conversely, the inequalities at just one selection suffice. -/
theorem of_equations (l : LatticeFacts P E) (c : ClosedLeaves) (ch : Chosen P E)
    (e : P.VacuumEnergyZero) (fr : ShortDistanceFrame freeM P)
    (s : Selection P.R) (h : FieldEquations P E) : Samples :=
  (at_selection l c ch e fr s).mpr (h s)

end SectorGap.FreeSamples

#print axioms SectorGap.FreeSamples.lift_of_polynomial
#print axioms SectorGap.FreeSamples.finite_polynomials
#print axioms SectorGap.FreeSamples.represent_onto
#print axioms SectorGap.FreeSamples.lift_iff
#print axioms SectorGap.FreeSamples.independent_iff

#print axioms SectorGap.FreeSamples.bound_iff
#print axioms SectorGap.FreeSamples.lift_mem
#print axioms SectorGap.FreeSamples.of_lift
#print axioms SectorGap.FreeSamples.at_frame
#print axioms SectorGap.FreeSamples.at_selection
#print axioms SectorGap.FreeSamples.equations
#print axioms SectorGap.FreeSamples.of_equations
