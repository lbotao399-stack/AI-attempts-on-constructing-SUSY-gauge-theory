import FdSlabClaim
import EbCClaim

/-!
# Scalar contact probes on individual words and dyadic approximations
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap ENNReal
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorValue InsertionEstimate WordEstimate ChiralValues
open scoped NNReal
open WordShift SlabTransfer OsReflection SlabCoefficients
namespace FieldReconstruction
variable {T : Theory} {I : Type}

abbrev SpaceTest := SchwartzMap (Fin 3 → ℝ) ℂ

abbrev SpatialKernel (T : Theory) (I : Type) :=
  T.L →ₗ[ℂ] SpaceTest →ₗ[ℂ] I → I → ℂ

abbrev Contacts (T : Theory) (I : Type) := ℕ → T.L → SpaceTest → I → I → ℂ

def ContactError (x y : ℕ → ℂ) : Prop := Tendsto (fun n => x n - y n) atTop (𝓝 0)

def ContactLinear (Q : Contacts T I) : Prop :=
  ∀ V W (g h : SpaceTest) (c : ℂ) j i,
    ContactError (fun n => Q n (V+W) g j i) (fun n => Q n V g j i + Q n W g j i) ∧
    ContactError (fun n => Q n (c • V) g j i) (fun n => c * Q n V g j i) ∧
    ContactError (fun n => Q n V (g+h) j i) (fun n => Q n V g j i + Q n V h j i) ∧
    ContactError (fun n => Q n V (c • g) j i) (fun n => c * Q n V g j i)

def ContactStar (Q : Contacts T I) : Prop :=
  ∀ V (g h : SpaceTest), HasCompactSupport g → (∀ x, h x = conj (g x)) →
    ∀ i j, ContactError (fun n => Q n V g j i) (fun n => conj (Q n (T.star V) h i j))

def ContactMove (P : tangent → I → I) (Q : Contacts T I) : Prop :=
  ∀ x V (g h : SpaceTest), HasCompactSupport g → (∀ y, h (y+x) = g y) →
    ∀ i j, ContactError (fun n => Q n V h (P (gridShift x) j) (P (gridShift x) i))
      (fun n => Q n V g j i)

def ContactReads (Q : Contacts T I) (J : SpatialKernel T I) : Prop :=
  ∀ V g j i, Tendsto (fun n => Q n V g j i) atTop (𝓝 (J V g j i))

def ContactSlabs (G : I → I → ℂ) (C : ℝ≥0 → I → I)
    (A : ℕ → I → I → ℂ) (L : ℝ) : Prop :=
  ∃ (m : ℕ → ℕ) (a : ∀ n, Fin (m n) → Term I) (d : ℕ → ℝ),
    (∀ n i, Valid G (a n i)) ∧ (∀ n, ∑ i, cost (a n i) ≤ d n) ∧ Tendsto d atTop (𝓝 L) ∧
    ∀ j i, CauchySeq (fun n => ∑ k, value G C (a n k) j i) ∧
      ContactError (fun n => A n j i) (fun n => ∑ k, value G C (a n k) j i)

def ContactBound (G : I → I → ℂ) (C : ℝ≥0 → I → I) (Q : Contacts T I) : Prop :=
  ∀ V, ∃ (j N : ℕ) (D : ℝ), 0 ≤ D ∧ ∀ g r,
    ContactSlabs G C (fun n u v => Q n V g (C (step r) u) (C (step r) v))
      (D * gridMass j g * (scale r ^ N)⁻¹)

def GridCoefficients (G : I → I → ℂ) (C : ℝ≥0 → I → I) (J : SpatialKernel T I) : Prop :=
  ∀ V, ∃ (j N : ℕ) (D : ℝ), 0 ≤ D ∧ ∀ g r,
    Approximates G C (fun u v => J V g (C (step r) u) (C (step r) v))
      (D * gridMass j g * (scale r ^ N)⁻¹)

#print axioms FieldReconstruction.SpaceTest
#print axioms FieldReconstruction.SpatialKernel
#print axioms FieldReconstruction.Contacts
#print axioms FieldReconstruction.ContactError
#print axioms FieldReconstruction.ContactLinear
#print axioms FieldReconstruction.ContactStar
#print axioms FieldReconstruction.ContactMove
#print axioms FieldReconstruction.ContactReads
#print axioms FieldReconstruction.ContactSlabs
#print axioms FieldReconstruction.ContactBound
#print axioms FieldReconstruction.GridCoefficients
end FieldReconstruction
