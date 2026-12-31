import Recon.Stmt.Tube
import Recon.Stmt.Points

/-!
# Nodes for `CovariantCyclic`

The vectors `A k V z` of `Points.lean` are moved by `U.lor B` to `A k (D(B) V) (B z)`. For rotations of space and for boosts this is `Acts`, continued from
Euclidean points. These elements generate the group. The law of the fields follows with a boundary value in the direction `B e₀`.
Source: Operators §6, proof of Theorem 3 (a), (c). The paper first builds the representation from the fields. Here the representation is given.
-/

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace Topology

open MeasureTheory Filter Complex Matrix GoT GoT.Theory LatticeGap LatticeDag LatticeDag.Sectors LatticeDag.FieldNodes

namespace Recon

variable {Label : Type} [AddCommGroup Label] [Module ℂ Label]

/-- Two functions, holomorphic on a convex open set, that agree at all Euclidean points near one of its points, agree. -/
def EuclidUnique : Prop :=
  ∀ k (N : Set (Fin k → Fin 4 → ℂ)), IsOpen N → Convex ℝ N → ∀ f g : (Fin k → Fin 4 → ℂ) → ℂ, DifferentiableOn ℂ f N → DifferentiableOn ℂ g N →
    ∀ x : Fin k → E4, euclid x ∈ N → (∀ᶠ y in 𝓝 x, f (euclid y) = g (euclid y)) → Set.EqOn f g N

/-! ## The group -/

/-- A property of products that holds for rotations of space and for boosts along the axes holds for all of `SL(2, ℂ)`. -/
def Generated : Prop :=
  ∀ P : SL2 → Prop, (∀ B : SL2, B.1 ∈ unitaryGroup (Fin 2) ℂ → P B) → (∀ (k : Fin 3) (t : ℝ) (B : SL2), B.1 = boost k t → P B) →
    (∀ B C, P B → P C → P (B * C)) → ∀ B, P B

/-- The Lorentz map on complex points. -/
def clor (B : SL2) {k : ℕ} (z : Fin k → Fin 4 → ℂ) : Fin k → Fin 4 → ℂ := fun j μ =>
  (lorentz B ((WithLp.equiv 2 (Fin 4 → ℝ)).symm fun ν => (z j ν).re) μ : ℂ) + (lorentz B ((WithLp.equiv 2 (Fin 4 → ℝ)).symm fun ν => (z j ν).im) μ : ℂ) * I

/-- The Lorentz group acts on the tube. -/
def TubeLorentz : Prop :=
  (∀ B k, ∀ z ∈ tubeP k, clor B z ∈ tubeP k) ∧ ∀ (B C : SL2) k (z : Fin k → Fin 4 → ℂ), clor (B * C) z = clor B (clor C z)

/-- The boost along the axis `k` as a matrix of spinors. -/
def boost (k : Fin 3) (z : ℂ) : M2 := Complex.cosh (z / 2) • 1 + Complex.sinh (z / 2) • pauli k.succ

/-- The boost along the axis `k` with a complex parameter. -/
def cboost (k : Fin 3) (t : ℂ) {n : ℕ} (z : Fin n → Fin 4 → ℂ) : Fin n → Fin 4 → ℂ := fun j μ =>
  if μ = 0 then cosh t * z j 0 + sinh t * z j k.succ else if μ = k.succ then sinh t * z j 0 + cosh t * z j k.succ else z j μ

/-- At real parameters it is the Lorentz map, at imaginary ones the Euclidean rotation of `Acts.boosts`. -/
def BoostGeometry : Prop :=
  ∀ k : Fin 3, (∀ (t : ℝ) (B : SL2), B.1 = boost k t → ∀ n (z : Fin n → Fin 4 → ℂ), clor B z = cboost k t z) ∧
    (∀ (t : ℝ) n (x x' : Fin n → E4), (∀ j, euc (x' j) = boost k (t * I) * euc (x j) * boost k (t * I)) → euclid x' = cboost k (t * I) (euclid x)) ∧
    ∀ (s t : ℂ) n (z : Fin n → Fin 4 → ℂ), cboost k (s + t) z = cboost k s (cboost k t z)

/-! ## Labels -/

/-- A turned label is a finite sum with polynomial coefficients, because the labels of each dimension are a finite-dimensional space. -/
def LabelPoly (Label : Type) [AddCommGroup Label] [Module ℂ Label] : Prop :=
  ∀ (o : Ops Label) (V : Label), ∃ (n : ℕ) (W : Fin n → Label) (p : Fin n → MvPolynomial (Bool × Fin 2 × Fin 2) ℂ), ∀ A B : SL2,
    o.rot (A, B) V = ∑ i, ((p i).eval fun q => if q.1 then A.1 q.2.1 q.2.2 else B.1 q.2.1 q.2.2) • W i

/-- The vectors are linear in each label, because `PointField.step` determines them. -/
def PointLinear : Prop :=
  ∀ T, Core T → ∀ κ, IsHeat κ → ∀ A, PointField T κ A → ∀ k (V : Fin k → T.L) (j : Fin k) (a : ℂ) (X Y : T.L), ∀ z ∈ tubeP k,
    (A k (Function.update V j (a • X + Y)) z : T.H) = a • (A k (Function.update V j X) z : T.H) + A k (Function.update V j Y) z

/-! ## The vectors at complex points are covariant -/

/-- `B` moves the vectors at complex points. -/
def Moves (T : Theory) (A : ∀ k, (Fin k → T.L) → (Fin k → Fin 4 → ℂ) → T.U.smooth) (B B' : SL2) : Prop :=
  ∀ k (V : Fin k → T.L), ∀ z ∈ tubeP k, T.U.lor B (A k V z) = (A k (fun j => T.rot (B, B') (V j)) (clor B z) : T.H)

/-- Rotations of space, from `Acts.spin`. -/
def SpinPoints (Label : Type) [AddCommGroup Label] [Module ℂ Label] : Prop :=
  ∀ (S : Schwinger Label) (G : Points Label) (o : Ops Label), Axioms S G o → ∀ (K : Space S o) (U : PoincareRep K.H) Ω φ, Acts K U → Quantized K U Ω φ → Core (raw K U Ω φ) →
    ∀ κ, IsHeat κ → ∀ A, PointField (raw K U Ω φ) κ A → (∀ k (V : Fin k → Label), IsAverage K A V) →
      ∀ B B' : SL2, B'.1 = B.1.map conj → B.1 ∈ unitaryGroup (Fin 2) ℂ → Moves (raw K U Ω φ) A B B'

/-- Boosts, from `Acts.boosts`. Both sides are holomorphic in the parameter in a strip and agree at small imaginary parameters. -/
def BoostPoints (Label : Type) [AddCommGroup Label] [Module ℂ Label] : Prop :=
  ∀ (S : Schwinger Label) (G : Points Label) (o : Ops Label), Axioms S G o → ∀ (K : Space S o) (U : PoincareRep K.H) Ω φ, Acts K U → Quantized K U Ω φ → Core (raw K U Ω φ) →
    ∀ κ, IsHeat κ → ∀ A, PointField (raw K U Ω φ) κ A → (∀ k (V : Fin k → Label), IsAverage K A V) →
      ∀ (k : Fin 3) (t : ℝ) (B B' : SL2), B'.1 = B.1.map conj → B.1 = boost k t → Moves (raw K U Ω φ) A B B'

/-! ## From the vectors to the fields. One theory, no words -/

/-- The boundary value of one more field can be taken along each direction in the forward cone. -/
def StepAny : Prop :=
  ∀ T, Core T → ∀ κ, IsHeat κ → ∀ A, PointField T κ A → ∀ k (V : Fin (k + 1) → T.L) (h : Test), HasCompactSupport h →
    ∀ n : E4, 0 < n 0 → ∑ s : Fin 3, n s.succ ^ 2 < n 0 ^ 2 → ∀ z ∈ tubeP k, ∀ u : T.H,
      Tendsto (fun σ : ℝ => ∫ x : E4, h x * ⟪u, (A (k + 1) V (Fin.cons (fun μ => (x μ : ℂ) + (σ * n μ : ℝ) * I) fun j μ => z j μ + (σ * n μ : ℝ) * I) : T.H)⟫_ℂ)
        (𝓝[>] 0) (𝓝 ⟪u, (T.field (V 0) h (A k (fun j => V j.succ) z) : T.H)⟫_ℂ)

/-- If `B` moves the vectors at complex points and these are total, `B` moves the fields. -/
def FieldMoves : Prop :=
  ∀ T, Core T → ∀ κ, IsHeat κ → ∀ A, PointField T κ A → Dense (Submodule.span ℂ {v : T.H | ∃ k V, ∃ z ∈ tubeP k, v = A k V z} : Set T.H) →
    ∀ B B' : SL2, B'.1 = B.1.map conj → Moves T A B B' → ∀ V (h h' : Test), (∀ x, h' (lorentz B x) = h x) → ∀ v : T.U.smooth,
      T.U.lor B (T.field V h v) = (T.field (T.rot (B, B') V) h' ⟨T.U.lor B v, PoincareRep.lor_mem v.2 B⟩ : T.H)

/-! ## Steps for `SpinPoints` and `BoostPoints` -/

/-- `U.lor B` turns the average of a word into the average over the moved points. -/
def WordMoves {S : Schwinger Label} {o : Ops Label} (K : Space S o) {U : PoincareRep K.H}
    (A : ∀ k, (Fin k → Label) → (Fin k → Fin 4 → ℂ) → U.smooth) (B B' : SL2) : Prop :=
  ∀ k (V : Fin k → Label) (f : Fin k → Test), Positive (word V f) → ∀ y : K.H, ⟪y, U.lor B (K.cls (word V f))⟫_ℂ =
    ∫ x : Fin k → E4, (∏ j, f j (x j)) * ⟪y, (A k (fun j => o.rot (B, B') (V j)) (clor B (euclid x)) : K.H)⟫_ℂ

/-- It is enough to move words. -/
def MovesOfWords (Label : Type) [AddCommGroup Label] [Module ℂ Label] : Prop :=
  ∀ (S : Schwinger Label) (G : Points Label) (o : Ops Label), Axioms S G o → ∀ (K : Space S o) (U : PoincareRep K.H) Ω φ, Core (raw K U Ω φ) →
    ∀ κ, IsHeat κ → ∀ A, PointField (raw K U Ω φ) κ A → (∀ k (V : Fin k → Label), IsAverage K A V) →
      ∀ B B' : SL2, WordMoves K A B B' → Moves (raw K U Ω φ) A B B'

/-- Rotations of space move words. -/
def SpinWords (Label : Type) [AddCommGroup Label] [Module ℂ Label] : Prop :=
  ∀ (S : Schwinger Label) (G : Points Label) (o : Ops Label), Axioms S G o → ∀ (K : Space S o) (U : PoincareRep K.H) Ω φ, Acts K U → Quantized K U Ω φ → Core (raw K U Ω φ) →
    ∀ κ, IsHeat κ → ∀ A, PointField (raw K U Ω φ) κ A → (∀ k (V : Fin k → Label), IsAverage K A V) →
      ∀ B B' : SL2, B'.1 = B.1.map conj → B.1 ∈ unitaryGroup (Fin 2) ℂ → WordMoves K A B B'

/-- The moved average is holomorphic in the parameter of the boost, and at small imaginary parameters it is the turned word. No `Acts`. -/
def BoostFamily (Label : Type) [AddCommGroup Label] [Module ℂ Label] : Prop :=
  ∀ (S : Schwinger Label) (G : Points Label) (o : Ops Label), Axioms S G o → ∀ (K : Space S o) (U : PoincareRep K.H) Ω φ, Core (raw K U Ω φ) →
    ∀ κ, IsHeat κ → ∀ A, PointField (raw K U Ω φ) κ A → (∀ k (V : Fin k → Label), IsAverage K A V) →
      ∀ (k : Fin 3) n (V : Fin n → Label) (f : Fin n → Test), Positive (word V f) → ∃ δ > 0, ∀ y : K.H, ∃ w : ℂ → ℂ,
        DifferentiableOn ℂ w {z | |z.im| < δ} ∧
        (∀ (t : ℝ) (B B' : SL2), B.1 = boost k t → B'.1 = B.1.map conj →
          w t = ∫ x : Fin n → E4, (∏ j, f j (x j)) * ⟪y, (A n (fun j => o.rot (B, B') (V j)) (clor B (euclid x)) : K.H)⟫_ℂ) ∧
        ∀ (t : ℝ) (B B' : SL2) F, |t| < δ → B.1 = boost k (t * I) → B'.1 = B.1ᵀ → Turned o B B' (word V f) F → w (t * I) = ⟪y, K.cls F⟫_ℂ

end Recon
