import EbCClaim

/-! The two thin-slab contributions in the delta expansion of Operators (22).
The first term uses no derivative and the second is the J-th commutator. -/
noncomputable section
open Filter Topology Set
open scoped SchwartzMap ComplexConjugate NNReal InnerProductSpace
open GoT GoT.Theory FieldReconstruction InsertionEstimate ChiralValues WordEstimate OsReflection
open WordShift SlabTransfer SlabCoefficients
namespace SlabDensity
variable {I : Type}

structure Pair (I : Type) where
  A : Module.End ℂ (I →₀ ℂ)
  D : Module.End ℂ (I →₀ ℂ)

def Board (G : I → I → ℂ) (a : Pair I) (R : ℝ) : Prop :=
  SlabFields.Reflected G a.A a.D ∧ ∃ C ρ : ℝ, 1 ≤ C ∧ 0 ≤ ρ ∧ C*ρ ≤ R ∧
    ∀ i, ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ j : ℕ in atTop, ∃ m : ℕ, m ≤ 2*(2^j)+2 ∧
      ‖form G (atom i) (((a.D * a.A) ^ (2^j)) (atom i))‖ ≤ L * C^m * ρ^(2*2^j : ℕ)

def width (n : ℕ) : ℝ≥0 := (1/2 : ℝ≥0) * (1/2 : ℝ≥0)^n

def split (s : ℝ≥0) (i : ℕ) : ℝ≥0 := s / ((i : ℝ≥0)+1)

def signed (J i : ℕ) : ℂ := (J.choose i : ℂ) * (-1)^(J-i)

def summand (a : Pair I) (s h : ℝ≥0) (R : ℝ) (c : ℂ) (i j : ℕ) : Term I :=
  ⟨c,a.A,a.D,R,split s i,split s j,h,i,j⟩

def terms (a b : Pair I) (s h : ℝ≥0) (R Q : ℝ) (J : ℕ) : Fin (J+2) → Term I :=
  Fin.cases (summand a s h R 1 0 0) (fun i : Fin (J+1) =>
    summand b s h Q (signed J i) i (J-i.val))

def density (G : I → I → ℂ) (C : ℝ≥0 → I → I) (a b : Pair I) (s h : ℝ≥0) (J : ℕ)
    (j i : I) : ℂ :=
  ∑ k, value G C (terms a b s h 0 0 J k) j i

def charge (J : ℕ) : ℝ :=
  1 + ∑ i : Fin (J+1), ‖signed J i‖ *
    (((J-i.val : ℕ) : ℝ)+1)^(J-i.val) * ((i.val : ℝ)+1)^i.val

def factor (k J : ℕ) : ℝ := charge J * 2^(k+J)

def TwoSlabs (G : I → I → ℂ) (C : ℝ≥0 → I → I) (A : I → I → ℂ)
    (D : ℝ) (n k j₀ : ℕ) : Prop :=
  ∃ (a b : Pair I) (h : ℕ → ℝ≥0),
    Board G a (D * (width n : ℝ)⁻¹ ^ (k+j₀+1)) ∧ Board G b (D * (width n : ℝ)⁻¹ ^ k) ∧
    (∀ r, 0 < h r) ∧ Tendsto (fun r => (h r : ℝ)) atTop (𝓝 0) ∧
    ∀ j i, Tendsto (fun r => density G C a b (width n) (h r) (j₀+3) j i) atTop (𝓝 (A j i))

def Expansion {T : Theory} (G : I → I → ℂ) (C : ℝ≥0 → I → I) (K : Kernel T I) : Prop :=
  ∀ V, ∃ (k j₀ : ℕ) (D : ℝ) (s : Finset (ℕ × ℕ)), 0 ≤ D ∧ ∀ f n,
    TwoSlabs G C (fun j i => K V f (C (step n) j) (C (step n) i))
      (D * s.sup (schwartzSeminormFamily ℂ E4 ℂ) f) n k j₀

def CoefficientClaim : Prop :=
  ∀ {I : Type} (G : I → I → ℂ) (C : ℝ≥0 → I → I) (A : I → I → ℂ) (D : ℝ) (n k j₀ : ℕ),
    0 ≤ D → TwoSlabs G C A D n k j₀ →
    Approximates G C A (factor k (j₀+3) * D * (scale n ^ (k+(j₀+3)))⁻¹)

def ExpansionClaim : Prop :=
  ∀ {T : Theory} {I : Type} (G : I → I → ℂ) (C : ℝ≥0 → I → I) (K : Kernel T I),
    Expansion G C K → FromSlabs G C K

def BoundClaim : Prop :=
  ∀ {T : Theory} (B : T.U.BorelCalculus) {I : Type} (C : ℝ≥0 → I → I)
    (E : I → T.U.smooth) (G : I → I → ℂ) (K : Kernel T I), T.U.SpectrumIn forwardCone →
    ShiftedWords B C E → Gram E G → Retreat C → Expansion G C K → FiniteBound E K

#print axioms SlabDensity.Pair
#print axioms SlabDensity.Board
#print axioms SlabDensity.width
#print axioms SlabDensity.split
#print axioms SlabDensity.signed
#print axioms SlabDensity.summand
#print axioms SlabDensity.terms
#print axioms SlabDensity.density
#print axioms SlabDensity.charge
#print axioms SlabDensity.factor
#print axioms SlabDensity.TwoSlabs
#print axioms SlabDensity.Expansion
#print axioms SlabDensity.CoefficientClaim
#print axioms SlabDensity.ExpansionClaim
#print axioms SlabDensity.BoundClaim
end SlabDensity
