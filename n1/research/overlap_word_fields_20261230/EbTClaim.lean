import EbPClaim

/-! The sharp density as a finite expression in genuine heat-damped
Hamiltonian powers. No limits of matrix coefficients occur in Identified. -/
noncomputable section
open Filter Topology Set
open scoped SchwartzMap ComplexConjugate NNReal InnerProductSpace
open GoT GoT.Theory FieldReconstruction InsertionEstimate ChiralValues WordEstimate OsReflection
open WordShift SlabTransfer SlabCoefficients SlabDensity
namespace SlabTrace
variable {T : Theory} {I : Type}

def Acts (E : I → T.U.smooth) (a : Pair I) (F : T.H →L[ℂ] T.H) : Prop :=
  ∀ x, F (WordEstimate.read E x) = (WordEstimate.read E (a.A x) : T.H)

def jet (B : T.U.BorelCalculus) (t : ℝ≥0) (i : ℕ) (v : T.U.smooth) : T.H :=
  B.read (heat t) (((T.U.P 0)^i) v)

def evaluate (B : T.U.BorelCalculus) (t : ℝ≥0) (J : ℕ) (F L : T.H →L[ℂ] T.H)
    (v w : T.U.smooth) : ℂ :=
  ⟪jet B t 0 w,F (jet B t 0 v)⟫_ℂ +
    ∑ i : Fin (J+1), signed J i * ⟪jet B t i w,L (jet B t (J-i.val) v)⟫_ℂ

def Identified (B : T.U.BorelCalculus) (E : I → T.U.smooth) (G : I → I → ℂ)
    (A : I → I → ℂ) (D : ℝ) (n k j₀ : ℕ) : Prop :=
  ∃ a b : Pair I,
    Board G a (D * (width n : ℝ)⁻¹ ^ (k+j₀+1)) ∧ Board G b (D * (width n : ℝ)⁻¹ ^ k) ∧
      ∀ F L, Acts E a F → Acts E b L →
        ∀ j i, A j i = evaluate B (width n) (j₀+3) F L (E i) (E j)

def SideClaim : Prop :=
  ∀ {T : Theory} (B : T.U.BorelCalculus) {I : Type} (C : ℝ≥0 → I → I)
    (E : I → T.U.smooth), ShiftedWords B C E → Retreat C →
    ∀ s : ℝ≥0, 0 < s → ∀ h : ℕ → ℝ≥0, (∀ r, 0 < h r) →
    Tendsto (fun r => (h r : ℝ)) atTop (𝓝 0) → ∀ m x,
    Tendsto (fun r => (WordEstimate.read E (side C (SlabDensity.split s m) (h r) m x) : T.H))
      atTop (𝓝 (jet B s m (WordEstimate.read E x)))

def ActionClaim : Prop :=
  ∀ {T : Theory} {I : Type} (E : I → T.U.smooth) (G : I → I → ℂ),
    Dense (Submodule.span ℂ (Set.range (fun i => (E i : T.H))) : Set T.H) → Gram E G →
    ∀ a : Pair I, ∀ R : ℝ, Board G a R → ∃! F, Acts E a F ∧ ‖F‖ ≤ R

def DensityClaim : Prop :=
  ∀ {T : Theory} (B : T.U.BorelCalculus) {I : Type} (C : ℝ≥0 → I → I)
    (E : I → T.U.smooth) (G : I → I → ℂ), ShiftedWords B C E → Retreat C → Gram E G →
    ∀ (a b : Pair I) (F L : T.H →L[ℂ] T.H), Acts E a F → Acts E b L →
    ∀ s : ℝ≥0, 0 < s → ∀ h : ℕ → ℝ≥0, (∀ r, 0 < h r) →
    Tendsto (fun r => (h r : ℝ)) atTop (𝓝 0) → ∀ J j i,
    Tendsto (fun r => density G C a b s (h r) J j i)
      atTop (𝓝 (evaluate B s J F L (E i) (E j)))

def IdentifiedClaim : Prop :=
  ∀ {T : Theory} (B : T.U.BorelCalculus) {I : Type} (C : ℝ≥0 → I → I)
    (E : I → T.U.smooth) (G : I → I → ℂ),
    Dense (Submodule.span ℂ (Set.range (fun i => (E i : T.H))) : Set T.H) →
    ShiftedWords B C E → Retreat C → Gram E G →
    ∀ (A : I → I → ℂ) (D : ℝ) (n k j₀ : ℕ), Identified B E G A D n k j₀ ↔
      TwoSlabs G C A D n k j₀

#print axioms SlabTrace.Acts
#print axioms SlabTrace.jet
#print axioms SlabTrace.evaluate
#print axioms SlabTrace.Identified
#print axioms SlabTrace.SideClaim
#print axioms SlabTrace.ActionClaim
#print axioms SlabTrace.DensityClaim
#print axioms SlabTrace.IdentifiedClaim
end SlabTrace
