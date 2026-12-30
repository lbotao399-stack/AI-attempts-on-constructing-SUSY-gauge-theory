import Recon.Stmt.Points

/-!
# Nodes for `RealTimeFields`

The central object is one bounded operator for each label and each `ε > 0`: `P ε = e^{-εH} φ(0) e^{-εH}`, the field at the point zero between
two heat operators. Its norm grows at most like a power of `1/ε` (`PointForm`). The words determine it (`Represents`), and it determines the
field at real time (`Gives`). Each law of the fields is a statement about `P`.
Source: Operators, Theorems 1 and 2 and Lemma 2 (a). The paper first makes sharp times and then points. Here both are done at once.
-/

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace Topology
open MeasureTheory Filter Complex GoT GoT.Theory LatticeGap LatticeDag LatticeDag.Sectors LatticeDag.FieldNodes

namespace Recon

section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (U : PoincareRep H) (κ : ℝ → Test)

/-- `e^{-εH}`, see `IsHeat`. -/
abbrev heat (ε : ℝ) : H →L[ℂ] H := Band.smear U (κ ε)

/-- `P ε = e^{-εH} φ(0) e^{-εH}` for a form `φ(0)` with polynomial energy bounds. -/
structure PointForm (P : ℝ → H →L[ℂ] H) : Prop where
  bound : ∃ (N : ℕ) (C : ℝ), ∀ ε, 0 < ε → ε ≤ 1 → ‖P ε‖ ≤ C / ε ^ N
  heat : ∀ ε σ, 0 < ε → 0 < σ → ∀ v, heat U κ σ (P ε (heat U κ σ v)) = P (ε + σ) v

/-- The space part of a point. -/
def space (x : E4) : E4 := x - x 0 • e0

/-- The operators `φ` are the field `φ(h) = ∫ h(x) U(x) φ(0) U(x)⁻¹ dx`, tested between two heat operators. -/
def Gives (P : ℝ → H →L[ℂ] H) (φ : Test → Module.End ℂ U.smooth) : Prop :=
  ∀ h ε, 0 < ε → ∀ (u v : H) (v' : U.smooth), (v' : H) = heat U κ ε v →
    ⟪heat U κ ε u, (φ h v' : H)⟫_ℂ = ∫ x, h x * ⟪U.trans (-x) u, P ε (U.trans (-x) v)⟫_ℂ

/-- The two clauses of `FieldLaws` about one field. -/
structure Bounded (φ : Test → Module.End ℂ U.smooth) : Prop where
  bound : ∃ N : ℕ, ∀ k, ∃ (C : ℝ) (s : Finset (ℕ × ℕ)), ∀ (h : Test) v,
    ‖(U.energy k (φ h v) : H)‖ ≤ C * s.sup (schwartzSeminormFamily ℂ E4 ℂ) h * ‖(U.energy (k + N) v : H)‖
  trans : ∀ y (h h' : Test), (∀ x, h' (x + y) = h x) → ∀ v : U.smooth,
    U.trans y (φ h v) = (φ h' ⟨U.trans y v, PoincareRep.trans_mem v.2 y⟩ : H)

end

/-! ## A form gives a field. No words -/

/-- A form with energy bounds, smeared in real space-time, is an operator on the smooth vectors, with energy bounds. -/
def FieldOfForm : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (U : PoincareRep H), U.SpectrumIn forwardCone →
    ∀ κ, IsHeat κ → ∀ P, PointForm U κ P → ∃ φ : Test →ₗ[ℂ] Module.End ℂ U.smooth, Bounded U φ ∧ Gives U κ P φ

/-- The field is determined by its form, and linearly. With `P = Q = R = 0` this says that the form zero gives the field zero. -/
def FieldLinear : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (U : PoincareRep H), U.SpectrumIn forwardCone →
    ∀ κ, IsHeat κ → ∀ P Q R φ φ' ψ, PointForm U κ P → PointForm U κ Q → Bounded U φ → Bounded U φ' → Bounded U ψ →
      Gives U κ P φ → Gives U κ Q φ' → Gives U κ R ψ → ∀ a : ℂ, (∀ ε > 0, R ε = a • P ε + Q ε) → ∀ h, ψ h = a • φ h + φ' h

/-! ## Words give a form -/

section
variable {S : Schwinger} {o : Ops} (K : Space S o) (U : PoincareRep K.H) (κ : ℝ → Test)

/-- `P` is the form of the label `V`: a word with `V` near time zero, between words after the time `2ε` on both sides. The two words are the words `F` and `L`
moved by `2ε`. -/
def Represents (V : Label) (P : ℝ → K.H →L[ℂ] K.H) : Prop :=
  ∀ ε, 0 < ε → ∀ F F₁ F' L L₁, Positive F → Moved ((2 * ε) • e0) F F₁ → Reflected o F₁ F' → Positive L → Moved ((2 * ε) • e0) L L₁ →
    ∀ h : Test, HasCompactSupport h → (∀ x ∈ tsupport h, |x 0| < ε) →
      val S (F' ++ (V, h) :: L₁) = ∫ x, h x * ⟪heat U κ (ε + x 0) (U.trans (-space x) (K.cls F)),
        P ε (heat U κ (ε - x 0) (U.trans (-space x) (K.cls L)))⟫_ℂ

end

/-- The smeared field near time zero is a bounded operator between heat operators. This is `OperatorBound` for vectors instead of words. -/
def Slab : Prop :=
  ∀ S G o, Axioms S G o → ∀ (K : Space S o) (U : PoincareRep K.H), Acts K U → U.SpectrumIn forwardCone → ∀ V,
    ∃ (N : ℕ) (C : ℝ) (s : Finset (ℕ × ℕ)), ∀ ε, 0 < ε → ε ≤ 1 → ∀ h : Test, HasCompactSupport h → (∀ x ∈ tsupport h, |x 0| ≤ ε / 2) →
      ∃ B : K.H →L[ℂ] K.H, ‖B‖ ≤ C / ε ^ N * s.sup (schwartzSeminormFamily ℂ E4 ℂ) h ∧
        ∀ F F₁ F' L L₁, Positive F → Moved (ε • e0) F F₁ → Reflected o F₁ F' → Positive L → Moved (ε • e0) L L₁ →
          ⟪K.cls F, B (K.cls L)⟫_ℂ = val S (F' ++ (V, h) :: L₁)

/-- Each label has a form. It is the limit of the operators in `Slab` for `h_r(x) = r⁻⁴ ρ(x/r)`, `r → 0`. Each derivative in `r` is a commutator with `H` and the
momenta, which is bounded between heat operators, and all of them are at most a fixed power of `1/r`. So the limit exists. -/
def FormOfLabel : Prop :=
  ∀ S G o, Axioms S G o → ∀ (K : Space S o) (U : PoincareRep K.H), Acts K U → U.SpectrumIn forwardCone → ∀ κ, IsHeat κ → ∀ V,
    ∃ P, PointForm U κ P ∧ Represents K U κ V P

/-- A label has only one form, and the form is linear in the label. -/
def FormLinear : Prop :=
  ∀ S G o, Axioms S G o → ∀ (K : Space S o) (U : PoincareRep K.H), Acts K U → U.SpectrumIn forwardCone → ∀ κ, IsHeat κ →
    ∀ (a : ℂ) V W P Q R, PointForm U κ P → PointForm U κ Q → PointForm U κ R → Represents K U κ V P → Represents K U κ W Q →
      Represents K U κ (a • V + W) R → ∀ ε > 0, R ε = a • P ε + Q ε

/-- The adjoint label has the adjoint form. The point zero is fixed by the reflection. -/
def FormStar : Prop :=
  ∀ S G o, Axioms S G o → ∀ (K : Space S o) (U : PoincareRep K.H), Acts K U → U.SpectrumIn forwardCone → ∀ κ, IsHeat κ →
    ∀ V P Q, PointForm U κ P → PointForm U κ Q → Represents K U κ V P → Represents K U κ (o.star V) Q →
      ∀ ε > 0, ∀ u v, ⟪u, P ε v⟫_ℂ = ⟪Q ε u, v⟫_ℂ

/-- The label of the derivative has the derivative of the form. In time the Euclidean derivative is `i` times the real one. -/
def FormDer : Prop :=
  ∀ S G o, Axioms S G o → ∀ (K : Space S o) (U : PoincareRep K.H), Acts K U → U.SpectrumIn forwardCone → ∀ κ, IsHeat κ →
    ∀ V μ P Q, PointForm U κ P → PointForm U κ Q → Represents K U κ V P → Represents K U κ (o.der μ V) Q →
      ∀ ε > 0, ∀ u v, HasDerivAt (fun t : ℝ => ⟪U.trans (-(t • EuclideanSpace.single μ (1 : ℝ))) u, P ε (U.trans (-(t • EuclideanSpace.single μ (1 : ℝ))) v)⟫_ℂ)
        ((if μ = 0 then -I else 1) * ⟪u, Q ε v⟫_ℂ) 0

/-- A null label has the form zero. -/
def FormNull : Prop :=
  ∀ S G o, Axioms S G o → ∀ (K : Space S o) (U : PoincareRep K.H), Acts K U → U.SpectrumIn forwardCone → ∀ κ, IsHeat κ →
    ∀ V ∈ null G, ∀ P, PointForm U κ P → Represents K U κ V P → ∀ ε > 0, P ε = 0

/-- Vectors of words are smooth. A word can be moved back a little. -/
def WordSmooth : Prop :=
  ∀ S G o, Axioms S G o → ∀ (K : Space S o) (U : PoincareRep K.H), Acts K U → U.SpectrumIn forwardCone → ∀ F, Positive F → K.cls F ∈ U.smooth

/-- The matrix elements of the field between words are those of `Quantized.matrix`. -/
def MatrixOfForm : Prop :=
  ∀ S G o, Axioms S G o → ∀ (K : Space S o) (U : PoincareRep K.H), Acts K U → U.SpectrumIn forwardCone → ∀ κ, IsHeat κ →
    ∀ V P (φ : Test → Module.End ℂ U.smooth), PointForm U κ P → Represents K U κ V P → Bounded U φ → Gives U κ P φ →
      ∀ F F' L, Positive F → Positive L → Reflected o F F' → ∃ δ > 0, ∃ w : ℂ → (Fin 3 → ℝ) → ℂ,
        ContinuousOn (fun p : ℂ × (Fin 3 → ℝ) => w p.1 p.2) {p | |p.1.im| < δ} ∧
        (∀ y, DifferentiableOn ℂ (fun z => w z y) {z | |z.im| < δ}) ∧
        (∀ h : Test, HasCompactSupport h → ∀ v : U.smooth, (v : K.H) = K.cls L →
          ⟪K.cls F, (φ h v : K.H)⟫_ℂ = ∫ x : E4, h x * w (x 0) fun j => x j.succ) ∧
        ∀ h : Test, HasCompactSupport h → (∀ x ∈ tsupport h, |x 0| < δ) →
          val S (F' ++ (V, h) :: L) = ∫ x : E4, h x * w (x 0 * I) fun j => x j.succ

/-! ## Laws of the field from laws of the form. No words -/

/-- Adjoint forms give adjoint fields. -/
def StarOfForm : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (U : PoincareRep H), U.SpectrumIn forwardCone →
    ∀ κ, IsHeat κ → ∀ P Q φ ψ, Bounded U φ → Bounded U ψ → Gives U κ P φ → Gives U κ Q ψ →
      (∀ ε > 0, ∀ u v, ⟪u, P ε v⟫_ℂ = ⟪Q ε u, v⟫_ℂ) →
      ∀ h h' : Test, (∀ x, h' x = conj (h x)) → ∀ v w : U.smooth, ⟪(w : H), (φ h v : H)⟫_ℂ = ⟪(ψ h' w : H), (v : H)⟫_ℂ

/-- The derivative of a form gives the derivative of the field, by an integration by parts. -/
def DerOfForm : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (U : PoincareRep H), U.SpectrumIn forwardCone →
    ∀ κ, IsHeat κ → ∀ P Q (φ ψ : Test →ₗ[ℂ] Module.End ℂ U.smooth) μ (c : ℂ), PointForm U κ P → PointForm U κ Q → Bounded U φ → Bounded U ψ → Gives U κ P φ → Gives U κ Q ψ →
      (∀ ε > 0, ∀ u v, HasDerivAt (fun t : ℝ => ⟪U.trans (-(t • EuclideanSpace.single μ (1 : ℝ))) u, P ε (U.trans (-(t • EuclideanSpace.single μ (1 : ℝ))) v)⟫_ℂ)
        (c * ⟪u, Q ε v⟫_ℂ) 0) →
      ∀ h h' : Test, (∀ x, h' x = fderiv ℝ h x (EuclideanSpace.single μ 1)) → c • ψ h = -φ h'

end Recon
