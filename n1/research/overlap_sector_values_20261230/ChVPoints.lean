import ChVSymbols

/-!
# Graded Euclidean time ordering and the noncoincident reconstruction criterion
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
namespace ChiralValues
variable {T : Theory}

open SectorValue

variable {n : ℕ}

def piece (T : Theory) (o : Bool) (V : T.L) : T.L :=
  (2 : ℂ)⁻¹ • (V + if o then -T.par V else T.par V)

def grade (σ : Equiv.Perm (Fin n)) (a : Fin n → Bool) : ℂ :=
  (-1 : ℂ) ^ (Finset.univ.filter fun ij : Fin n × Fin n =>
    ij.1 < ij.2 ∧ σ ij.2 < σ ij.1 ∧ a (σ ij.1) = true ∧ a (σ ij.2) = true).card

def order (x : Fin n → E4) : Equiv.Perm (Fin n) := Tuple.sort fun i => x i 0

def gap (x : Fin n → E4) (i : Fin n) : ℝ :=
  if u : i.val + 1 < n then x (order x ⟨i.val + 1,u⟩) 0 - x (order x i) 0 else 0

def atZero (y : E4) : E4 := y - EuclideanSpace.single 0 (y 0)

def orderedTerm (T : Theory) (D : (E4 → ℂ) → Module.End ℂ T.U.smooth)
    (V : Fin n → T.L) (x : Fin n → E4) (h : Fin n → Test) (a : Fin n → Bool) :
    Module.End ℂ T.U.smooth :=
  Kernels T D (List.ofFn fun i =>
    (piece T (a (order x i)) (V (order x i)),h (order x i),heat (gap x i)))

def ordered (T : Theory) (D : (E4 → ℂ) → Module.End ℂ T.U.smooth)
    (V : Fin n → T.L) (x : Fin n → E4) (h : Fin n → Test) : Module.End ℂ T.U.smooth :=
  ∑ a : Fin n → Bool, grade (order x) a • orderedTerm T D V x h a

def moment (T : Theory) (z : T.L →ₗ[ℂ] (T.H →L[ℂ] T.H)) (V : Fin n → T.L) :
    T.H →L[ℂ] T.H := (List.ofFn fun i => z (V i)).prod

def Reconstructs (T : Theory) (D : (E4 → ℂ) → Module.End ℂ T.U.smooth)
    (V : Fin n → T.L) (w : T.H) (v : T.U.smooth) (F : (Fin n → E4) → ℂ) : Prop :=
  ContinuousOn F {x | Function.Injective x} ∧
  ∀ x : Fin n → E4, Function.Injective (fun i => x i 0) →
    ∃ h : Fin n → ℕ → Test, (∀ i, ShrinksTo (atZero (x i)) (h i)) ∧
      Tendsto (fun j => ⟪w,(ordered T D V x (fun i => h i j) v : T.H)⟫_ℂ)
        atTop (𝓝 (F x))

def OrderedClaim : Prop :=
  ∀ {T : Theory}, Seed T → Graded T → ChargeLift.Data T → T.a ≠ 0 →
    EnergyBound T → Spin T → ∀ E : T.H → T.U.smooth, Projection T E →
    ∀ z, Values T E z → ∀ B : T.U.BorelCalculus, ∀ D, Realizes B D →
    ∀ {n : ℕ} (V : Fin n → T.L), (∀ i, Chiral T (V i)) →
    ∀ (x : Fin n → E4) (h : Fin n → Test), (∀ i, ∫ y, h i y = 1) →
    ∀ v : T.H, (E (ordered T D V x h (E v)) : T.H) = moment T z V (E v)

def PointClaim : Prop :=
  ∀ {T : Theory}, Seed T → Graded T → ChargeLift.Data T → T.a ≠ 0 →
    EnergyBound T → Spin T → ∀ E : T.H → T.U.smooth, Projection T E →
    ∀ z, Values T E z → ∀ B : T.U.BorelCalculus, ∀ D, Realizes B D →
    ∀ {n : ℕ} (V : Fin n → T.L), (∀ i, Chiral T (V i)) →
    ∀ (w : T.H) (v : T.U.smooth), Fixed T w → Fixed T v →
      (∃ F, Reconstructs T D V w v F) ∧
      ∀ F, Reconstructs T D V w v F → ∀ x : Fin n → E4, Function.Injective x →
        F x = ⟪w,moment T z V (v : T.H)⟫_ℂ

#print axioms ChiralValues.piece
#print axioms ChiralValues.grade
#print axioms ChiralValues.order
#print axioms ChiralValues.gap
#print axioms ChiralValues.atZero
#print axioms ChiralValues.orderedTerm
#print axioms ChiralValues.ordered
#print axioms ChiralValues.moment
#print axioms ChiralValues.Reconstructs
#print axioms ChiralValues.OrderedClaim
#print axioms ChiralValues.PointClaim
end ChiralValues
