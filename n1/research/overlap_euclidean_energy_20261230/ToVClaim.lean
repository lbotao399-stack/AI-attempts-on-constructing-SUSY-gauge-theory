import ChVPoints

/-! From ordered positive-time matrix elements to real-time norm totality.
The initial heat time is the earliest time. Later gaps and parity signs
are exactly those of ChiralValues.ordered. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open GoT GoT.Theory ChiralValues SectorValue
namespace EuclideanTotal
variable {T : Theory} {n : ℕ}

def Positive (x : Fin (n+1) → E4) : Prop :=
  (∀ i, 0 < x i 0) ∧ Function.Injective (fun i => x i 0)

def AtPoints (B : T.U.BorelCalculus) (D : (E4 → ℂ) → Module.End ℂ T.U.smooth)
    (V : Fin (n+1) → T.L) (x : Fin (n+1) → E4) (y : T.H) : Prop :=
  ∀ w : T.H, ∃ h : Fin (n+1) → ℕ → Test, (∀ i, ShrinksTo (atZero (x i)) (h i)) ∧
    Tendsto (fun j => ⟪w,B.read (heat (x (order x 0) 0))
      (ordered T D V x (fun i => h i j) T.Ω : T.H)⟫_ℂ) atTop (𝓝 ⟪w,y⟫_ℂ)

def pointSet (B : T.U.BorelCalculus) (D : (E4 → ℂ) → Module.End ℂ T.U.smooth) : Set T.H :=
  insert (T.Ω : T.H) {y | ∃ (m : ℕ) (V : Fin (m+1) → T.L) (x : Fin (m+1) → E4),
    Positive x ∧ AtPoints B D V x y}

/-- A smeared positive-time word is specified by its weak matrix elements.
Joint weights are allowed. Time diagonals may be discarded almost everywhere. -/
def Packet (B : T.U.BorelCalculus) (D : (E4 → ℂ) → Module.End ℂ T.U.smooth) (y : T.H) : Prop :=
  ∃ (m : ℕ) (V : Fin (m+1) → T.L) (g : (Fin (m+1) → E4) → ℂ)
    (F : (Fin (m+1) → E4) → T.H),
    (∀ᵐ x, g x ≠ 0 → Positive x ∧ AtPoints B D V x (F x)) ∧
    ∀ w : T.H, ⟪w,y⟫_ℂ = ∫ x, g x * ⟪w,F x⟫_ℂ

/-- Each positive-time class has a finite expansion in smeared Euclidean words. -/
def Reconstructed {I : Type} (T : Theory) (E : I → T.H) : Prop :=
  ∃ (B : T.U.BorelCalculus) (D : (E4 → ℂ) → Module.End ℂ T.U.smooth),
    Realizes B D ∧ ∀ i, E i ∈ Submodule.span ℂ (insert (T.Ω : T.H) {y | Packet B D y})

def PointsClaim : Prop :=
  ∀ {T : Theory}, LocalCore.Translations T → EnergyBound T →
    ∀ (B : T.U.BorelCalculus) (D : (E4 → ℂ) → Module.End ℂ T.U.smooth), Realizes B D →
    Dense (Submodule.span ℂ (pointSet B D) : Set T.H) → LocalCore.Total T.U T.localVectors

def TotalClaim : Prop :=
  ∀ {T : Theory}, LocalCore.Translations T → EnergyBound T →
    ∀ {I : Type} (E : I → T.H), Dense (Submodule.span ℂ (range E) : Set T.H) →
      Reconstructed T E → LocalCore.Total T.U T.localVectors

def Consequences : Prop :=
  ∀ {T : Theory}, LocalCore.Translations T → EnergyBound T →
    ∀ {I : Type} (E : I → T.H), Dense (Submodule.span ℂ (range E) : Set T.H) →
      Reconstructed T E →
      LocalCore.Total T.U T.localVectors ∧
      (∀ v k, ∀ ε > 0, ∃ w ∈ T.localVectors, ‖(T.U.energy k (v-w) : T.H)‖ < ε) ∧
      ((∀ n, FiniteDimensional ℂ (T.dim n)) → (∀ V, ∃ n, V ∈ T.dim n) →
        TopologicalSpace.SeparableSpace T.H)

#print axioms EuclideanTotal.Positive
#print axioms EuclideanTotal.AtPoints
#print axioms EuclideanTotal.pointSet
#print axioms EuclideanTotal.Packet
#print axioms EuclideanTotal.Reconstructed
#print axioms EuclideanTotal.PointsClaim
#print axioms EuclideanTotal.TotalClaim
#print axioms EuclideanTotal.Consequences
end EuclideanTotal
