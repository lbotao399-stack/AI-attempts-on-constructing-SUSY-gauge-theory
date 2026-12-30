import EbDClaim

/-! From sharp positive-time bounds at exactly the slab scales 3 / (4 · 2^n)
to the two-sided polynomial estimate. -/
noncomputable section
open Filter Topology Set
open scoped SchwartzMap ComplexConjugate NNReal
open GoT GoT.Theory FieldReconstruction InsertionEstimate ChiralValues WordEstimate OsReflection
open WordShift
namespace SlabTransfer

def scale (n : ℕ) : ℝ := (1/2 : ℝ)^n

def step (n : ℕ) : ℝ≥0 := (3/4 : ℝ≥0) * (1/2 : ℝ≥0)^n

def shift {I : Type} (C : ℝ≥0 → I → I) (t : ℝ≥0) : Module.End ℂ (I →₀ ℂ) :=
  Finsupp.linearCombination ℂ (fun i => atom (C t i))

def size {T : Theory} {I : Type} (E : I → T.U.smooth) (x : I →₀ ℂ) : ℝ :=
  ‖(WordEstimate.read E x : T.H)‖

def Retreat {I : Type} (C : ℝ≥0 → I → I) : Prop :=
  (∀ s t i, C s (C t i) = C (s+t) i) ∧ ∀ i, ∃ t j, 0 < t ∧ C t j = i

def Sharp {T : Theory} {I : Type} (C : ℝ≥0 → I → I) (E : I → T.U.smooth) (A : I → I → ℂ)
    (D : ℝ) (N : ℕ) : Prop :=
  ∀ n x y, ‖form A (shift C (step n) y) (shift C (step n) x)‖ ≤
    D * (scale n ^ N)⁻¹ * size E x * size E y

def Thermal {T : Theory} {I : Type} (C : ℝ≥0 → I → I) (E : I → T.U.smooth) (K : Kernel T I) : Prop :=
  ∀ V, ∃ (N : ℕ) (D : ℝ) (s : Finset (ℕ × ℕ)), 0 ≤ D ∧
    ∀ f, Sharp C E (K V f) (D * s.sup (schwartzSeminormFamily ℂ E4 ℂ) f) N

def PowerClaim : Prop :=
  ∀ {T : Theory} (B : T.U.BorelCalculus) {I : Type} (C : ℝ≥0 → I → I)
    (E : I → T.U.smooth), ShiftedWords B C E → ∀ t : ℝ≥0, 0 < t → ∀ m x,
    size E (((1 - shift C t) ^ m) x) ≤
      (t : ℝ)^m * ‖(T.U.energy m (WordEstimate.read E x) : T.H)‖

def SharpClaim : Prop :=
  ∀ {T : Theory} (B : T.U.BorelCalculus) {I : Type} (C : ℝ≥0 → I → I)
    (E : I → T.U.smooth), T.U.SpectrumIn forwardCone → ShiftedWords B C E → Retreat C →
    ∀ (A : I → I → ℂ) (D : ℝ) (N : ℕ), 0 ≤ D → Sharp C E A D N → ∀ x y,
      ‖form A y x‖ ≤ 3 * D * (2^(N+1) : ℝ)^2 *
        ‖(T.U.energy (N+1) (WordEstimate.read E x) : T.H)‖ *
        ‖(T.U.energy (N+1) (WordEstimate.read E y) : T.H)‖

def ThermalClaim : Prop :=
  ∀ {T : Theory} (B : T.U.BorelCalculus) {I : Type} (C : ℝ≥0 → I → I)
    (E : I → T.U.smooth) (K : Kernel T I), T.U.SpectrumIn forwardCone →
    ShiftedWords B C E → Retreat C → Thermal C E K → FiniteBound E K

#print axioms SlabTransfer.scale
#print axioms SlabTransfer.step
#print axioms SlabTransfer.shift
#print axioms SlabTransfer.size
#print axioms SlabTransfer.Retreat
#print axioms SlabTransfer.Sharp
#print axioms SlabTransfer.Thermal
#print axioms SlabTransfer.PowerClaim
#print axioms SlabTransfer.SharpClaim
#print axioms SlabTransfer.ThermalClaim
end SlabTransfer
