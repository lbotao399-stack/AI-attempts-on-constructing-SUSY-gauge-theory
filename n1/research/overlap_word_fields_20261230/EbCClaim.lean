import EbYClaim
import SlbClaim

/-! Scalar data for limits of finite slab combinations, with discrete
Hamiltonian derivatives on both sides and arbitrary finite word insertions. -/
noncomputable section
open Filter Topology Set
open scoped SchwartzMap ComplexConjugate NNReal InnerProductSpace
open GoT GoT.Theory FieldReconstruction InsertionEstimate ChiralValues WordEstimate OsReflection
open WordShift SlabTransfer
namespace SlabCoefficients
variable {I : Type}

def difference (C : ℝ≥0 → I → I) (s h : ℝ≥0) : Module.End ℂ (I →₀ ℂ) :=
  ((h : ℝ) : ℂ)⁻¹ • (shift C s * (1 - shift C h))

def side (C : ℝ≥0 → I → I) (s h : ℝ≥0) (m : ℕ) : Module.End ℂ (I →₀ ℂ) :=
  shift C s * (difference C s h)^m

structure Term (I : Type) where
  coeff : ℂ
  insert : Module.End ℂ (I →₀ ℂ)
  reflected : Module.End ℂ (I →₀ ℂ)
  rate : ℝ
  widthL : ℝ≥0
  widthR : ℝ≥0
  gap : ℝ≥0
  orderL : ℕ
  orderR : ℕ

def Valid (G : I → I → ℂ) (a : Term I) : Prop :=
  0 ≤ a.rate ∧ 0 < a.widthL ∧ 0 < a.widthR ∧ 0 < a.gap ∧
    SlabFields.Reflected G a.insert a.reflected ∧
    SlabFields.Growth G a.insert a.reflected a.rate

def cost (a : Term I) : ℝ :=
  ‖a.coeff‖ * a.rate * (a.widthR : ℝ)⁻¹ ^ a.orderR * (a.widthL : ℝ)⁻¹ ^ a.orderL

def value (G : I → I → ℂ) (C : ℝ≥0 → I → I) (a : Term I) (j i : I) : ℂ :=
  a.coeff * form G (side C a.widthL a.gap a.orderL (atom j))
    (a.insert (side C a.widthR a.gap a.orderR (atom i)))

def Approximates (G : I → I → ℂ) (C : ℝ≥0 → I → I) (A : I → I → ℂ) (L : ℝ) : Prop :=
  ∃ (m : ℕ → ℕ) (a : ∀ n, Fin (m n) → Term I) (d : ℕ → ℝ),
    (∀ n i, Valid G (a n i)) ∧ (∀ n, ∑ i, cost (a n i) ≤ d n) ∧ Tendsto d atTop (𝓝 L) ∧
    ∀ j i, Tendsto (fun n => ∑ k, value G C (a n k) j i) atTop (𝓝 (A j i))

def Gram {T : Theory} (E : I → T.U.smooth) (G : I → I → ℂ) : Prop :=
  ∀ j i, ⟪(E j : T.H),(E i : T.H)⟫_ℂ = G j i

def FromSlabs {T : Theory} (G : I → I → ℂ) (C : ℝ≥0 → I → I) (K : Kernel T I) : Prop :=
  ∀ V, ∃ (N : ℕ) (D : ℝ) (s : Finset (ℕ × ℕ)), 0 ≤ D ∧
    ∀ f n, Approximates G C (fun j i => K V f (C (step n) j) (C (step n) i))
      (D * s.sup (schwartzSeminormFamily ℂ E4 ℂ) f * (scale n ^ N)⁻¹)

def SideClaim : Prop :=
  ∀ {T : Theory} (B : T.U.BorelCalculus) {I : Type} (C : ℝ≥0 → I → I)
    (E : I → T.U.smooth), ShiftedWords B C E → ∀ s h : ℝ≥0, 0 < s → 0 < h → ∀ m x,
    size E (side C s h m x) ≤ (s : ℝ)⁻¹ ^ m * size E x

def LimitClaim : Prop :=
  ∀ {T : Theory} (B : T.U.BorelCalculus) {I : Type} (C : ℝ≥0 → I → I)
    (E : I → T.U.smooth) (G A : I → I → ℂ) (L : ℝ),
    ShiftedWords B C E → Gram E G → Approximates G C A L →
    ∀ x y, ‖form A y x‖ ≤ L * size E x * size E y

def BoundClaim : Prop :=
  ∀ {T : Theory} (B : T.U.BorelCalculus) {I : Type} (C : ℝ≥0 → I → I)
    (E : I → T.U.smooth) (G : I → I → ℂ) (K : Kernel T I), T.U.SpectrumIn forwardCone →
    ShiftedWords B C E → Gram E G → Retreat C → FromSlabs G C K → FiniteBound E K

#print axioms SlabCoefficients.difference
#print axioms SlabCoefficients.side
#print axioms SlabCoefficients.Term
#print axioms SlabCoefficients.Valid
#print axioms SlabCoefficients.cost
#print axioms SlabCoefficients.value
#print axioms SlabCoefficients.Approximates
#print axioms SlabCoefficients.Gram
#print axioms SlabCoefficients.FromSlabs
#print axioms SlabCoefficients.SideClaim
#print axioms SlabCoefficients.LimitClaim
#print axioms SlabCoefficients.BoundClaim
end SlabCoefficients
