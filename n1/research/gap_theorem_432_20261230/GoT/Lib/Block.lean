import GoT.Lib.Point

/-!
# Fields as bounded operators on energy bands, and the hook tensor

Shared terms for the bridge from `SYM` to `XuGap.gap_of_resolutions`.
-/

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace

open Complex Matrix Filter Topology MeasureTheory

namespace GoT

namespace PoincareRep

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (U : PoincareRep H)

/-- The projection onto the band `[0, E]`, on the whole Hilbert space. -/
def cut (E : ℝ) : H →L[ℂ] H := (U.low E).starProjection

/-- `U(x)` as a bounded operator. -/
def tr (x : E4) : H →L[ℂ] H := (U.trans x).toContinuousLinearEquiv.toContinuousLinearMap

/-- `A` is the energy `H 1_{[0,d]}(H)`. -/
def IsHP (d : ℝ) (A : H →L[ℂ] H) : Prop :=
  A = A.comp (U.cut d) ∧ ∀ v : U.smooth, (v : H) ∈ U.low d → A v = U.P 0 v

end PoincareRep

namespace Theory

variable (T : Theory)

/-- `X` is the point field `φ_V(0)` between two vectors of energy at most `E`. -/
def IsBlock (E : ℝ) (V : T.L) (X : T.H →L[ℂ] T.H) : Prop :=
  X = (T.U.cut E).comp (X.comp (T.U.cut E)) ∧
  ∀ (h : Test) (v w : T.U.smooth), (v : T.H) ∈ T.U.low E → (w : T.H) ∈ T.U.low E →
    ⟪(w : T.H), (T.field V h v : T.H)⟫_ℂ =
      ∫ x, h x * ⟪T.U.trans (-x) w, X (T.U.trans (-x) v)⟫_ℂ

open Classical in
def block (E : ℝ) (V : T.L) : T.H →L[ℂ] T.H :=
  if h : ∃ X, T.IsBlock E V X then h.choose else 0

end Theory

end GoT
