import EbOrder
import OsSpaceClaim

/-! A scalar kernel on individual words, with the bra as first index.
Only finite sums occur in the bound. No field on a quotient is assumed. -/
noncomputable section
open Filter Topology Set
open scoped SchwartzMap ComplexConjugate
open GoT GoT.Theory FieldReconstruction OsReflection InsertionEstimate
namespace WordEstimate

abbrev Kernel (T : Theory) (I : Type) :=
  T.L →ₗ[ℂ] Test →ₗ[ℂ] I → I → ℂ

def read {T : Theory} {I : Type} (E : I → T.U.smooth) :
    (I →₀ ℂ) →ₗ[ℂ] T.U.smooth := Finsupp.linearCombination ℂ E

def FiniteBound {T : Theory} {I : Type} (E : I → T.U.smooth) (K : Kernel T I) : Prop :=
  ∀ V, ∃ (N m : ℕ) (C : ℝ) (s : Finset (ℕ × ℕ)), 0 ≤ C ∧ ∀ (h : Test) x y,
    ‖form (K V h) y x‖ ≤ C * s.sup (schwartzSeminormFamily ℂ E4 ℂ) h *
      ‖(T.U.energy N (read E x) : T.H)‖ * ‖(T.U.energy m (read E y) : T.H)‖

def Matches {T : Theory} {I : Type} (E : I → T.U.smooth) (K : Kernel T I)
    (B : MatrixForm T) : Prop :=
  ∀ V f x y, B V f (read E x) (read E y) = form (K V f) y x

def AtomicTime {T : Theory} {I : Type} (E : I → T.U.smooth) (K : Kernel T I) : Prop :=
  ∃ d : I → ℕ → (I →₀ ℂ),
    (∀ i, Converges T (fun n => read E (d i n)) (T.U.energy 1 (E i))) ∧
      ∀ V f i j, Tendsto (fun n =>
        form (K V f) (d j n) (atom i) - form (K V f) (atom j) (d i n))
        atTop (𝓝 (Complex.I * K V (dt 0 f) j i))

def ExtendClaim : Prop :=
  ∀ {T : Theory} {I : Type} (E : I → T.U.smooth) (K : Kernel T I),
    Core T (Submodule.span ℂ (Set.range E)) → FiniteBound E K →
    ∃! B : MatrixForm T, Matches E K B ∧ ∀ V, ∃ N m, Bilateral T B V N m

def WordClaim : Prop :=
  ∀ {T : Theory} {I : Type} (E : I → T.U.smooth) (K : Kernel T I),
    T.U.SpectrumIn forwardCone → Core T (Submodule.span ℂ (Set.range E)) →
    FiniteBound E K → AtomicTime E K →
    ∃! B : MatrixForm T, Matches E K B ∧ WeakTime T B ∧ ScalarBound T B

#print axioms WordEstimate.Kernel
#print axioms WordEstimate.read
#print axioms WordEstimate.FiniteBound
#print axioms WordEstimate.Matches
#print axioms WordEstimate.AtomicTime
#print axioms WordEstimate.ExtendClaim
#print axioms WordEstimate.WordClaim
end WordEstimate
