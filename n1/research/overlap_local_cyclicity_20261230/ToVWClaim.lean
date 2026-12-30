import ToVAClaim

/-! Positive gaps on both sides of a sharp insertion. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open GoT GoT.Theory ChiralValues InsertionEstimate FieldReconstruction
namespace SharpCyclic
variable {T : Theory}

def Sandwich (B : T.U.BorelCalculus) (A : MatrixForm T) (Z : T.L) (f : Test)
    (s t : ℝ) (R : T.H →L[ℂ] T.H) : Prop :=
  ∀ (x y : T.H) (v w : T.U.smooth), (v : T.H) = B.read (heat s) x →
    (w : T.H) = B.read (heat t) y → ⟪y,R x⟫_ℂ = A Z f v w

def SandwichClaim : Prop :=
  ∀ {T : Theory} (B : T.U.BorelCalculus) {A : MatrixForm T}, SharpBound A →
    ∀ (Z : T.L) (f : Test) {s t : ℝ}, 0 < s → 0 < t →
      ∃! R, Sandwich B A Z f s t R

def IncreaseClaim : Prop :=
  ∀ {T : Theory} {B : T.U.BorelCalculus} {A : MatrixForm T} {Z : T.L} {f : Test}
    {s t : ℝ} {R : T.H →L[ℂ] T.H}, 0 < s → 0 < t →
    Sandwich B A Z f s t R → ∀ {u v : ℝ}, 0 < u → 0 < v →
      Sandwich B A Z f (s+u) (t+v) (B.read (heat v) * R * B.read (heat u))

def Regularized (T : Theory) (R : T.H →L[ℂ] T.H) : Prop :=
  (∀ x, R x ∈ T.U.smooth) ∧ ∀ k, ∃ C : ℝ, 0 ≤ C ∧
    ∀ (x : T.H) (v : T.U.smooth), (v : T.H) = R x → ‖(T.U.energy k v : T.H)‖ ≤ C * ‖x‖

def HullClaim : Prop :=
  ∀ {T : Theory} {I : Type} {E : I → T.U.smooth} {A : MatrixForm T} {F : OperatorField T}
    (B : T.U.BorelCalculus), (∀ x, T.U.trans x T.Ω = T.Ω) → TraceZero A → SharpBound A →
    PlaneField E A F → ∀ (Z : T.L) (f : Test) {s t : ℝ}, 0 < s → 0 < t →
      ∃! R, Sandwich B A Z f s t R ∧ Regularized T R ∧
        ∀ x ∈ hull (withField T F), R x ∈ hull (withField T F)

#print axioms SharpCyclic.Sandwich
#print axioms SharpCyclic.SandwichClaim
#print axioms SharpCyclic.IncreaseClaim
#print axioms SharpCyclic.Regularized
#print axioms SharpCyclic.HullClaim
end SharpCyclic
