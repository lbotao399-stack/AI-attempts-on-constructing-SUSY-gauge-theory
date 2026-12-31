import Recon.Stmt.Fields

/-!
# Steps for the two large nodes `FieldOfForm` and `FormOfLabel`

`FieldOfForm` follows from `EnergyMono`, `Smeared` and `FormTaylor`. `FormOfLabel` follows from `DensityBound` and `WordDensity`: the word has a smooth density
in the position of the label `V`, so its value at the point zero exists, and only a bound is needed.
-/

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace Topology

open MeasureTheory Filter Complex GoT GoT.Theory LatticeGap LatticeDag LatticeDag.Sectors LatticeDag.FieldNodes

namespace Recon

variable {Label : Type} [AddCommGroup Label] [Module ℂ Label]

/-! ## Steps for `FieldOfForm` -/

/-- Shared. The matrix elements of a field are limits of integrals over its form. -/
def FieldLimit : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (U : PoincareRep H), U.SpectrumIn forwardCone →
    ∀ κ, IsHeat κ → ∀ P φ, Bounded U φ → Gives U κ P φ → ∀ (h : Test) (u : H) (v : U.smooth),
      Tendsto (fun ε => ∫ x, h x * ⟪U.trans (-x) u, P ε (U.trans (-x) (v : H))⟫_ℂ) (𝓝[>] 0) (𝓝 ⟪u, (φ h v : H)⟫_ℂ)

/-- Shared. `‖v‖ ≤ ‖(1 + H) v‖`, and `Hⁱ` costs at most `(1 + H)ⁱ`. -/
def EnergyMono : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (U : PoincareRep H), U.SpectrumIn forwardCone →
    ∀ (i j k : ℕ) (v : U.smooth), i ≤ j → ‖(U.energy k ((U.P 0 ^ i) v) : H)‖ ≤ ‖(U.energy (k + j) v : H)‖

/-- A bounded operator `B`, smeared: `∫ h(x) U(x) B U(x)⁻¹ dx` maps smooth vectors to smooth vectors and loses no energy. -/
def Smeared : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (U : PoincareRep H), U.SpectrumIn forwardCone →
    ∀ B : H →L[ℂ] H, ∃ T : Test →ₗ[ℂ] Module.End ℂ U.smooth,
      (∀ h (u : H) (v : U.smooth), ⟪u, (T h v : H)⟫_ℂ = ∫ x, h x * ⟪U.trans (-x) u, B (U.trans (-x) (v : H))⟫_ℂ) ∧
      ∀ k, ∃ (C : ℝ) (s : Finset (ℕ × ℕ)), ∀ (h : Test) v,
        ‖(U.energy k (T h v) : H)‖ ≤ C * s.sup (schwartzSeminormFamily ℂ E4 ℂ) h * ‖(U.energy k v : H)‖

/-- Taylor at `t = 1` for `t ↦ ⟪u, P (ε + t) v⟫`, evaluated at `t = 0`. A form with energy bounds is a finite sum `Σ Hⁱ B_j H^{j-i}` with bounded `B_j`.
`B_j = P 1 / j!` for `j < M` and `B_M = ∫₀¹ t^{M-1} / (M-1)! P t dt` with `M = N + 1`. No resolvent and no Gamma function. -/
def FormTaylor : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (U : PoincareRep H), U.SpectrumIn forwardCone →
    ∀ κ, IsHeat κ → ∀ P, PointForm U κ P → ∃ (M : ℕ) (B : ℕ → H →L[ℂ] H), ∀ ε > 0, ∀ (u v : H) (u' v' : U.smooth),
      (u' : H) = heat U κ ε u → (v' : H) = heat U κ ε v →
        ⟪u, P ε v⟫_ℂ = ∑ j ∈ Finset.range (M + 1), ∑ i ∈ Finset.range (j + 1),
          (j.choose i : ℂ) * ⟪((U.P 0 ^ i) u' : H), B j ((U.P 0 ^ (j - i)) v' : H)⟫_ℂ

/-- Shared. The laws of `e^{-εH}` for positive energy. -/
structure HeatLaws {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (U : PoincareRep H) (κ : ℝ → Test) : Prop where
  norm : ∀ ε > 0, ∀ v, ‖heat U κ ε v‖ ≤ ‖v‖
  add : ∀ ε > 0, ∀ σ > 0, ∀ v, heat U κ ε (heat U κ σ v) = heat U κ (ε + σ) v
  symm : ∀ ε > 0, ∀ u v, ⟪heat U κ ε u, v⟫_ℂ = ⟪u, heat U κ ε v⟫_ℂ
  trans : ∀ ε y v, heat U κ ε (U.trans y v) = U.trans y (heat U κ ε v)
  tendsto : ∀ v, Tendsto (fun ε => heat U κ ε v) (𝓝[>] 0) (𝓝 v)
  mem : ∀ ε v, heat U κ ε v ∈ U.smooth
  momentum : ∀ ε > 0, ∀ μ v, ‖(U.P μ ⟨heat U κ ε v, mem ε v⟩ : H)‖ ≤ ‖v‖ / ε
  deriv : ∀ ε > 0, ∀ v, HasDerivAt (fun t => heat U κ t v) (-(U.P 0 ⟨heat U κ ε v, mem ε v⟩ : H)) ε

def HeatCalculus : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (U : PoincareRep H), U.SpectrumIn forwardCone →
    ∀ κ, IsHeat κ → HeatLaws U κ

/-- For `MatrixOfForm`: `z ↦ e^{izH} v` on the upper half plane. -/
def HeatFlow : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (U : PoincareRep H), U.SpectrumIn forwardCone →
    ∀ κ, IsHeat κ → ∀ v : H, ∃ u : ℂ → H, DifferentiableOn ℂ u {z | 0 < z.im} ∧ ∀ (t σ : ℝ), 0 < σ → u (t + σ * I) = U.trans (t • e0) (heat U κ σ v)

/-! ## Steps for `FormOfLabel` and the laws of the form -/

/-- Words. A word with the label `V` near time zero has a smooth density in the position of `V`. -/
def WordDensity (Label : Type) [AddCommGroup Label] [Module ℂ Label] : Prop :=
  ∀ (S : Schwinger Label) (G : Points Label) (o : Ops Label), Axioms S G o → ∀ V, ∀ ε > 0, ∀ F F₁ F' L L₁, Positive F → Moved (ε • e0) F F₁ → Reflected o F₁ F' → Positive L → Moved (ε • e0) L L₁ →
    ∃ w : E4 → ℂ, ContDiffOn ℝ ∞ w {x | |x 0| < ε} ∧
      ∀ h : Test, HasCompactSupport h → (∀ x ∈ tsupport h, |x 0| < ε) → val S (F' ++ (V, h) :: L₁) = ∫ x, h x * w x

/-- Functions only. A smooth function is bounded at one point by its integrals against derivatives of test functions.
Proof: Taylor at `r = δ`, evaluated at `r = 0`, for `f r = ∫ ρ y * W (r • y)`. -/
def PointBound : Prop :=
  ∀ s : Finset (ℕ × ℕ), ∃ (M : ℕ) (C : ℝ), ∀ δ, 0 < δ → δ ≤ 1 → ∀ W : E4 → ℂ, ContDiffOn ℝ ∞ W {x | |x 0| < δ} → ∀ A : ℝ, 0 ≤ A →
    (∀ j ≤ M, ∀ (i : Fin j → Fin 4) (h : Test), HasCompactSupport h → (∀ x ∈ tsupport h, |x 0| ≤ δ / 4) →
      ‖∫ x, _root_.LineDeriv.iteratedLineDerivOpCLM ℂ Test (fun k => EuclideanSpace.single (i k) (1 : ℝ)) h x * W x‖ ≤ A / δ ^ j * s.sup (schwartzSeminormFamily ℂ E4 ℂ) h) →
    ‖W 0‖ ≤ C * A / δ ^ M

/-- No words. Each derivative of the test function is a commutator with a momentum, and costs a factor `1/η` between heat operators. -/
def HeatCommutator : Prop :=
  ∀ j : ℕ, ∃ C : ℝ, ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (U : PoincareRep H), U.SpectrumIn forwardCone →
    ∀ κ, IsHeat κ → ∀ η > 0, ∀ (B : Test → H →L[ℂ] H) (A : ℝ) (s : Finset (ℕ × ℕ)),
      let D : Set Test := {h | HasCompactSupport h ∧ ∀ x ∈ tsupport h, |x 0| ≤ η / 2}
      (∀ h ∈ D, ‖B h‖ ≤ A * s.sup (schwartzSeminormFamily ℂ E4 ℂ) h) →
      (∀ (a : ℂ), ∀ h ∈ D, ∀ h' ∈ D, B (a • h + h') = a • B h + B h') →
      (∀ σ > 0, ∀ a : E4, |a 0| < σ → ∀ h ∈ D, ∀ h' ∈ D, (∀ x, h' (x + a) = h x) → ∀ u v,
        ⟪heat U κ (σ + a 0) (U.trans (-space a) u), B h (heat U κ (σ - a 0) (U.trans (-space a) v))⟫_ℂ = ⟪heat U κ σ u, B h' (heat U κ σ v)⟫_ℂ) →
      ∀ (i : Fin j → Fin 4) (h : Test), HasCompactSupport h → (∀ x ∈ tsupport h, |x 0| ≤ η / 4) → ∀ u v,
        ‖⟪heat U κ η u, B (_root_.LineDeriv.iteratedLineDerivOpCLM ℂ Test (fun k => EuclideanSpace.single (i k) (1 : ℝ)) h) (heat U κ η v)⟫_ℂ‖ ≤
          C / η ^ j * A * s.sup (schwartzSeminormFamily ℂ E4 ℂ) h * ‖u‖ * ‖v‖

/-- The density at the point zero is a bounded form on the vectors. From `Slab`, `WordDensity`, `PointBound`, `HeatCommutator`, `WordHeat`. -/
def DensityBound (Label : Type) [AddCommGroup Label] [Module ℂ Label] : Prop :=
  ∀ (S : Schwinger Label) (G : Points Label) (o : Ops Label), Axioms S G o → ∀ (K : Space S o) (U : PoincareRep K.H), Acts K U → U.SpectrumIn forwardCone → ∀ V,
    ∃ (N : ℕ) (C : ℝ), ∀ ε, 0 < ε → ε ≤ 1 → ∀ n m (c : Fin n → ℂ) (d : Fin m → ℂ) (F F₁ F' : Fin n → Wd Label) (L L₁ : Fin m → Wd Label)
      (w : Fin n → Fin m → E4 → ℂ),
      (∀ i, Positive (F i) ∧ Moved (ε • e0) (F i) (F₁ i) ∧ Reflected o (F₁ i) (F' i)) → (∀ j, Positive (L j) ∧ Moved (ε • e0) (L j) (L₁ j)) →
      (∀ i j, ContDiffOn ℝ ∞ (w i j) {x | |x 0| < ε} ∧ ∀ h : Test, HasCompactSupport h → (∀ x ∈ tsupport h, |x 0| < ε) →
        val S (F' i ++ (V, h) :: L₁ j) = ∫ x, h x * w i j x) →
      ‖∑ i, ∑ j, conj (c i) * d j * w i j 0‖ ≤ C / ε ^ N * ‖∑ i, c i • K.cls (F i)‖ * ‖∑ j, d j • K.cls (L j)‖

/-- Shared by `FormLinear`, `FormStar`, `FormDer`, `FormNull`. The form of `V` between words is the density of `V`, at each point near time zero. -/
def FormAtWords (Label : Type) [AddCommGroup Label] [Module ℂ Label] : Prop :=
  ∀ (S : Schwinger Label) (G : Points Label) (o : Ops Label), Axioms S G o → ∀ (K : Space S o) (U : PoincareRep K.H), Acts K U → U.SpectrumIn forwardCone → ∀ κ, IsHeat κ →
    ∀ V P, PointForm U κ P → Represents K U κ V P → ∀ ε > 0, ∀ F F₁ F' L L₁, Positive F → Moved ((2 * ε) • e0) F F₁ → Reflected o F₁ F' →
      Positive L → Moved ((2 * ε) • e0) L L₁ → ∀ w : E4 → ℂ, ContinuousOn w {x | |x 0| < ε} →
      (∀ h : Test, HasCompactSupport h → (∀ x ∈ tsupport h, |x 0| < ε) → val S (F' ++ (V, h) :: L₁) = ∫ x, h x * w x) →
      (∀ x : E4, |x 0| < ε → w x = ⟪heat U κ (ε + x 0) (U.trans (-space x) (K.cls F)), P ε (heat U κ (ε - x 0) (U.trans (-space x) (K.cls L)))⟫_ℂ) ∧
      w 0 = ⟪K.cls F, P (2 * ε) (K.cls L)⟫_ℂ

end Recon
