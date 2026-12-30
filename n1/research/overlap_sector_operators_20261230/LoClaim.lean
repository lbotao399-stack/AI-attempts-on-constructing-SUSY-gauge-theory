import VcStatements

/-!
# One boost, projected Euclidean turns, and the mixed weak commutant
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner
namespace LorentzCorner

/-- The spin boost of rapidity log 4. -/
def axis : SL2 := ⟨!![(2:ℂ),0;0,1/2], by norm_num [Matrix.det_fin_two]⟩

/-- Scalar small-angle data for a projected Euclidean word in a single plane.
The same positive measure gives its two Laplace moments near zero and the real
part of a single unitary matrix coefficient. The radius may depend on the angle. -/
def Turn (T : Theory) (c : ℝ → T.H) : Prop :=
  Continuous c ∧ Function.Periodic (fun a => ‖c a‖ ^ 2) (2 * Real.pi) ∧
  ∀ a : ℝ, ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧
    (⟪c a, T.U.lor axis (c a)⟫_ℂ).re = ∫ s, Real.cos (Real.log 4 * s) ∂μ ∧
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| < δ →
      Integrable (fun s => Real.exp (-2 * t * s)) μ ∧
      ‖c (a+t)‖ ^ 2 = (∫ s, Real.exp (-2 * t * s) ∂μ) ∧
      (⟪c a, c (a+t)⟫_ℂ).re = ∫ s, Real.exp (-t * s) ∂μ

/-- The totality test is on the unprojected words. -/
def Euclidean (T : Theory) {ι : Type} (E : T.H → T.U.smooth)
    (F : ι → ℝ → T.H) : Prop :=
  Dense ((Submodule.span ℂ (Set.range fun i => F i 0)) : Set T.H) ∧
  ∀ i, Turn T (fun a => E (F i a))

def Covariant (T : Theory) : Prop :=
  ∀ V (A A' : SL2) (h h' : Test), A'.1 = A.1.map conj →
    (∀ x, h' (lorentz A x) = h x) → ∀ v : T.U.smooth,
    T.U.lor A (T.field V h v) =
      (T.field (T.rot (A, A') V) h' ⟨T.U.lor A v, PoincareRep.lor_mem v.2 A⟩ : T.H)

def Invariant (T : Theory) : Prop :=
  ∀ v : T.H, Fixed T v → ∀ A : SL2, T.U.lor A v = v

def Central (T : Theory) : Prop :=
  ∀ B : T.H →L[ℂ] T.H, Single T B →
    ∀ (x : E4) (A : SL2) (v : T.H), B (T.U.trans x (T.U.lor A v)) = T.U.trans x (T.U.lor A (B v))

def TurnClaim : Prop :=
  ∀ {T : Theory} {c : ℝ → T.H}, Turn T c →
    (∀ a, c a = c 0) ∧ (c (2 * Real.pi) = -c 0 → c 0 = 0) ∧
    ∀ A : SL2, T.U.lor A (c 0) = c 0

def InvarianceClaim : Prop :=
  ∀ {T : Theory} {ι : Type} {E : T.H → T.U.smooth} {F : ι → ℝ → T.H},
    Projection T E → Euclidean T E F → Invariant T

def SymmetryClaim : Prop :=
  ∀ {T : Theory}, Seed T → Covariant T → Invariant T → Central T

def Criterion : Prop :=
  ∀ {T : Theory}, Seed T → Graded T → Covariant T →
    (Invariant T ↔ ∀ v : T.H, Fixed T v → T.U.lor axis v = v) ∧
    (Invariant T ↔ Central T)

def LiftClaim : Prop :=
  ∀ {T : Theory} {ι : Type} {E : T.H → T.U.smooth} {F : ι → ℝ → T.H},
    Seed T → Covariant T → Projection T E → Euclidean T E F →
    ∀ z B : T.H →L[ℂ] T.H, Lifts T z B →
    ∀ (x : E4) (A : SL2) (v : T.H), B (T.U.trans x (T.U.lor A v)) = T.U.trans x (T.U.lor A (B v))

#print axioms LorentzCorner.axis
#print axioms LorentzCorner.Turn
#print axioms LorentzCorner.Euclidean
#print axioms LorentzCorner.Covariant
#print axioms LorentzCorner.Invariant
#print axioms LorentzCorner.Central
#print axioms LorentzCorner.TurnClaim
#print axioms LorentzCorner.InvarianceClaim
#print axioms LorentzCorner.SymmetryClaim
#print axioms LorentzCorner.Criterion
#print axioms LorentzCorner.LiftClaim
end LorentzCorner
