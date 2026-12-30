import VaClaim
import CoreClaim

/-!
# Reconstruction tests on an arbitrary common subspace, with no vacuum hypotheses
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap ENNReal
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorValue
namespace FieldReconstruction
variable {T : Theory}

def Converges (T : Theory) (u : ℕ → T.U.smooth) (v : T.U.smooth) : Prop :=
  ∀ k, Tendsto (fun n => ‖(T.U.energy k (v - u n) : T.H)‖) atTop (𝓝 0)

def Core (T : Theory) (W : Submodule ℂ T.U.smooth) : Prop :=
  ∀ v, ∃ u, (∀ n, u n ∈ W) ∧ Converges T u v

def Bound (T : Theory) : Prop :=
  ∀ V, ∃ (N : ℕ) (C : ℝ) (s : Finset (ℕ × ℕ)), ∀ (h : Test) v,
    ‖(T.field V h v : T.H)‖ ≤ C * s.sup (schwartzSeminormFamily ℂ E4 ℂ) h *
      ‖(T.U.energy N v : T.H)‖

def WeakStar (T : Theory) (W : Submodule ℂ T.U.smooth) : Prop :=
  ∀ V (f g : Test), HasCompactSupport f → (∀ x, g x = conj (f x)) →
    ∀ v ∈ W, ∀ w ∈ W, ⟪(w : T.H),(T.field V f v : T.H)⟫_ℂ =
      ⟪(T.field (T.star V) g w : T.H),(v : T.H)⟫_ℂ

def WeakMove (T : Theory) (W : Submodule ℂ T.U.smooth) : Prop :=
  ∀ V y (f g : Test), HasCompactSupport f → (∀ x, g (x + y) = f x) →
    ∀ v ∈ W, ∀ w ∈ W, ⟪(w : T.H),T.U.trans y (T.field V f v)⟫_ℂ =
      ⟪(w : T.H),(T.field V g ⟨T.U.trans y v,PoincareRep.trans_mem v.2 y⟩ : T.H)⟫_ℂ

def Adjoints (T : Theory) : Prop :=
  ∀ V (f g : Test), (∀ x, g x = conj (f x)) → ∀ v w : T.U.smooth,
    ⟪(w : T.H),(T.field V f v : T.H)⟫_ℂ = ⟪(T.field (T.star V) g w : T.H),(v : T.H)⟫_ℂ

def op (T : Theory) (V : T.L) (f : Test) : LinearPMap ℂ T.H T.H :=
  ⟨T.U.smooth, T.U.smooth.subtype.comp (T.field V f)⟩

def Regular (T : Theory) (W : Submodule ℂ T.U.smooth) : Prop :=
  Dense (T.U.smooth : Set T.H) ∧ ∀ V (f : Test),
    (op T V f).IsClosable ∧ (op T V f).closure.IsClosed ∧
    (op T V f).closure.HasCore (W.map T.U.smooth.subtype) ∧
    (∀ g : Test, (∀ x, g x = conj (f x)) → (op T (T.star V) g).closure ≤ (op T V f).adjoint) ∧
    ∀ v : T.U.smooth, Continuous (fun h : Test => (T.field V h v : T.H))

def CoreClaim : Prop :=
  ∀ {T : Theory} (W : Submodule ℂ T.U.smooth),
    LocalCore.Stable T.U W → LocalCore.Total T.U W → Core T W

def StarClaim : Prop :=
  ∀ {T : Theory} (W : Submodule ℂ T.U.smooth), Core T W →
    Bound T → WeakStar T W → Adjoints T

def MoveClaim : Prop :=
  ∀ {T : Theory} (W : Submodule ℂ T.U.smooth), Core T W →
    Bound T → WeakMove T W → Translations T

def RegularClaim : Prop :=
  ∀ {T : Theory} (W : Submodule ℂ T.U.smooth), LocalCore.Total T.U W →
    Core T W → Bound T → WeakStar T W → Regular T W

def StableClaim : Prop :=
  ∀ {T : Theory} (W : Submodule ℂ T.U.smooth),
    LocalCore.Stable T.U W → LocalCore.Total T.U W → EnergyBound T →
    WeakStar T W → WeakMove T W → Adjoints T ∧ Translations T ∧ Regular T W

#print axioms FieldReconstruction.Converges
#print axioms FieldReconstruction.Core
#print axioms FieldReconstruction.Bound
#print axioms FieldReconstruction.WeakStar
#print axioms FieldReconstruction.WeakMove
#print axioms FieldReconstruction.Adjoints
#print axioms FieldReconstruction.op
#print axioms FieldReconstruction.Regular
#print axioms FieldReconstruction.CoreClaim
#print axioms FieldReconstruction.StarClaim
#print axioms FieldReconstruction.MoveClaim
#print axioms FieldReconstruction.RegularClaim
#print axioms FieldReconstruction.StableClaim
end FieldReconstruction
