import FdPlaneClaim
import ChVSymbols

/-! Invariance of the closed local subspace at sharp time, prior to cyclicity. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open GoT GoT.Theory ChiralValues InsertionEstimate FieldReconstruction
namespace SharpCyclic

abbrev hull (T : Theory) : Submodule ℂ T.H :=
  (T.localVectors.map T.U.smooth.subtype).topologicalClosure

def TraceClaim : Prop :=
  ∀ {T : Theory} {I : Type} {E : I → T.U.smooth} {A : MatrixForm T} {F : OperatorField T},
    (∀ x, T.U.trans x T.Ω = T.Ω) → TraceZero A → SharpBound A → PlaneField E A F →
    ∀ Z (f : Test) (v w : T.U.smooth),
      (v : T.H) ∈ hull (withField T F) → (w : T.H) ∈ (hull (withField T F))ᗮ →
      A Z f v w = 0

def HeatOrthClaim : Prop :=
  ∀ {T : Theory} {I : Type} {E : I → T.U.smooth} {A : MatrixForm T} {F : OperatorField T}
    (B : T.U.BorelCalculus), (∀ x, T.U.trans x T.Ω = T.Ω) → PlaneField E A F →
    ∀ {t : ℝ}, 0 < t → ∀ {w : T.H}, w ∈ (hull (withField T F))ᗮ →
    B.read (heat t) w ∈ (hull (withField T F))ᗮ

def OrthDenseClaim : Prop :=
  ∀ {T : Theory} {I : Type} {E : I → T.U.smooth} {A : MatrixForm T} {F : OperatorField T}
    (_B : T.U.BorelCalculus), (∀ x, T.U.trans x T.Ω = T.Ω) → PlaneField E A F →
    ∀ {w : T.H}, w ∈ (hull (withField T F))ᗮ →
    ∃ z : ℕ → T.U.smooth, (∀ n, (z n : T.H) ∈ (hull (withField T F))ᗮ) ∧
      Tendsto (fun n => (z n : T.H)) atTop (𝓝 w)

#print axioms SharpCyclic.hull
#print axioms SharpCyclic.TraceClaim
#print axioms SharpCyclic.HeatOrthClaim
#print axioms SharpCyclic.OrthDenseClaim
end SharpCyclic
