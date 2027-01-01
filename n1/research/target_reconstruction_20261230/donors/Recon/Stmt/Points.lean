import Recon.Stmt.Tube

/-!
# Nodes for `TubeContinuation`

`A k V z = φ_{V₀}(z₀) ⋯ φ_{V_{k-1}}(z_{k-1}) Ω` is a vector for complex points `z` in a tube. One recursion, `PointField.step`, determines it.
A word vector of the Euclidean theory is an average of such vectors at Euclidean points (`WordVector`). This is shown one field at a time (`OneField`).
Source: Operators §5, Lemma 2 and §6.
-/

noncomputable section

open scoped ContDiff SchwartzMap InnerProductSpace Topology

open MeasureTheory Filter Complex GoT GoT.Theory LatticeGap LatticeDag LatticeDag.Sectors LatticeDag.FieldNodes

namespace Recon

variable {Label : Type} [AddCommGroup Label] [Module ℂ Label]

/-- The tube with the additional point zero in front: the first point also has its imaginary part in the forward cone. -/
def tubeP (k : ℕ) : Set (Fin k → Fin 4 → ℂ) := {z | (Fin.cons 0 z : Fin (k + 1) → Fin 4 → ℂ) ∈ tube (k + 1)}

/-- The real point `x` moved by `iσ` in time. -/
def up (σ : ℝ) (x : E4) : Fin 4 → ℂ := fun μ => (x μ : ℂ) + if μ = 0 then (σ : ℂ) * I else 0

/-- All points moved by `iσ` in time. -/
def upAll {k : ℕ} (σ : ℝ) (z : Fin k → Fin 4 → ℂ) : Fin k → Fin 4 → ℂ := fun j μ => z j μ + if μ = 0 then (σ : ℂ) * I else 0

/-- `κ σ` represents `e^{-σH}`: its symbol is `e^{-σp⁰}` on the forward cone. -/
def IsHeat (κ : ℝ → Test) : Prop :=
  ∃ β : E4 → ℂ, (∀ p ∈ forwardCone, β p = 1) ∧ ∀ ε > 0, ∀ p, PoincareRep.symbol (κ ε) p = β p * cexp (-(ε * p 0 : ℝ))

/-- The vectors `φ_{V₀}(z₀) ⋯ φ_{V_{k-1}}(z_{k-1}) Ω` for points in the tube. -/
structure PointField (T : Theory) (κ : ℝ → Test) (A : ∀ k, (Fin k → T.L) → (Fin k → Fin 4 → ℂ) → T.U.smooth) : Prop where
  zero : ∀ V z, A 0 V z = T.Ω
  cont : ∀ k V, ContinuousOn (fun z => (A k V z : T.H)) (tubeP k)
  hol : ∀ k V (u : T.H), DifferentiableOn ℂ (fun z => ⟪u, (A k V z : T.H)⟫_ℂ) (tubeP k)
  trans : ∀ k V (a : E4), ∀ z ∈ tubeP k, T.U.trans a (A k V z) = (A k V fun j μ => z j μ + a μ : T.H)
  /-- Integrated over the real part of the first point, one more field is the operator `e^{-σH} φ(h)`. -/
  step : ∀ k (V : Fin (k + 1) → T.L) (h : Test), HasCompactSupport h → ∀ σ > 0, ∀ z ∈ tubeP k, ∀ u : T.H,
    ∫ x, h x * ⟪u, (A (k + 1) V (Fin.cons (up σ x) (upAll σ z)) : T.H)⟫_ℂ =
      ⟪u, Band.smear T.U (κ σ) (T.field (V 0) h (A k (fun j => V j.succ) z))⟫_ℂ

/-! ## One theory -/

/-- The smearings with functions of all points: smooth vectors, compatible with one more field and with translations. -/
def Tower : Prop :=
  ∀ T : Theory, FieldLaws T → (∀ x, T.U.trans x T.Ω = T.Ω) → ∃ Φ : ∀ k, (Fin k → T.L) → 𝓢(Fin k → E4, ℂ) →L[ℂ] T.H,
    (∀ k V, IsSmearing T V (Φ k V)) ∧ (∀ k V (a : E4) P, Φ k V (tr (fun _ => a) P) = T.U.trans a (Φ k V P)) ∧
    ∃ m : ∀ k V P, Φ k V P ∈ T.U.smooth, ∀ k (V : Fin (k + 1) → T.L) h P Q, (∀ y, Q y = h (y 0) * P fun j => y j.succ) →
      Φ (k + 1) V Q = T.field (V 0) h ⟨Φ k (fun j => V j.succ) P, m _ _ P⟩

/-- The Schwartz functions `R z` that represent the points `z`, with the recursion behind `PointField.step`. -/
def PointKernels : Prop :=
  ∃ κ, IsHeat κ ∧ ∃ R : ∀ k, (Fin k → Fin 4 → ℂ) → 𝓢(Fin k → E4, ℂ), (∀ z y, R 0 z y = 1) ∧
    (∀ k, ContinuousOn (R k) (tubeP k) ∧ ∀ w : 𝓢(Fin k → E4, ℂ) →L[ℂ] ℂ, DifferentiableOn ℂ (fun z => w (R k z)) (tubeP k)) ∧
    (∀ k (a : E4), ∀ z ∈ tubeP k, R k (fun j μ => z j μ + a μ) = tr (fun _ => a) (R k z)) ∧
    ∀ k σ, 0 < σ → ∀ z ∈ tubeP k, ∀ (x : E4) y, R (k + 1) (Fin.cons (up σ x) (upAll σ z)) y =
      κ σ (y 0 - x) * R k z fun j => y j.succ - (y 0 - x)

/-- The vectors at complex points are limits of local vectors. -/
def PointsLocal (T : Theory) (A : ∀ k, (Fin k → T.L) → (Fin k → Fin 4 → ℂ) → T.U.smooth) : Prop :=
  ∀ k V, ∀ z ∈ tubeP k, (A k V z : T.H) ∈ closure (T.U.smooth.subtype '' (T.localVectors : Set T.U.smooth))

/-- The vectors at complex points exist. -/
def PointVectors : Prop := ∀ T, Core T → ∀ κ, IsHeat κ → ∃ A, PointField T κ A ∧ PointsLocal T A

/-- At the points of the boundary value the vectors are the chains of fields and heat operators. A step for `Boundary`. -/
def PointChain : Prop :=
  ∀ T, Core T → ∀ κ, IsHeat κ → ∀ A, PointField T κ A → ∀ n (V : Fin (n + 1) → T.L) (h : Fin (n + 1) → Test),
    (∀ j, HasCompactSupport (h j)) → ∀ ε > 0, ∀ u : T.H,
      ∫ x : Fin (n + 1) → E4, (∏ j, h j (x j)) *
        ⟪u, (A (n + 1) V (fun j μ => (x j μ : ℂ) + if μ = 0 then (ε * (j.val + 1) : ℝ) * I else 0) : T.H)⟫_ℂ =
        ⟪u, Band.smear T.U (κ ε) (chain T n V h fun _ => κ ε)⟫_ℂ

/-- Their vacuum components are the function in the tube. -/
def Boundary : Prop :=
  ∀ T, Core T → ∀ κ, IsHeat κ → ∀ A, PointField T κ A → ∀ k (V : Fin k → T.L), ∃ W, Continues T V W ∧
    (∀ z ∈ tubeP k, W z = ⟪(T.Ω : T.H), (A k V z : T.H)⟫_ℂ) ∧ ∀ z ∈ tube k, ∀ σ : ℝ, W (upAll σ z) = W z

/-! ## Spectrum from the Euclidean clauses -/

/-- The empty word is invariant. -/
def VacuumFixed (Label : Type) [AddCommGroup Label] [Module ℂ Label] : Prop :=
  ∀ (S : Schwinger Label) (G : Points Label) (o : Ops Label), Axioms S G o → ∀ (K : Space S o) (U : PoincareRep K.H), Acts K U → ∀ x, U.trans x (K.cls []) = K.cls []

/-- The norms of the vectors of a word moved to later times are bounded. -/
def WordBounded (Label : Type) [AddCommGroup Label] [Module ℂ Label] : Prop :=
  ∀ (S : Schwinger Label) (G : Points Label) (o : Ops Label), Axioms S G o → ∀ (K : Space S o) F (Ft : ℝ → Wd Label), Positive F → (∀ t ≥ 0, Moved (t • e0) F (Ft t)) →
    ∃ C : ℝ, ∀ t ≥ 0, ‖K.cls (Ft t)‖ ≤ C

/-- If `t ↦ e^{itH} v` continues to the upper half plane and is bounded on the imaginary axis, `v` has no negative energies. -/
def HalfSpectrum : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (U : PoincareRep H) (v : H) (u : ℂ → H),
    ContinuousOn u {z | 0 ≤ z.im} → DifferentiableOn ℂ u {z | 0 < z.im} → (∀ t : ℝ, u t = U.trans (t • e0) v) →
    (∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → ‖u (t * I)‖ ≤ C) →
    ∀ f : Test, Disjoint (tsupport (PoincareRep.symbol f)) {p | 0 ≤ p 0} → ∫ x, f x • U.trans x v = 0

/-- The energy is positive, because the correlation functions are bounded for large translations in time. -/
def EnergyPositive (Label : Type) [AddCommGroup Label] [Module ℂ Label] : Prop :=
  ∀ (S : Schwinger Label) (G : Points Label) (o : Ops Label), Axioms S G o → ∀ (K : Space S o) (U : PoincareRep K.H), Acts K U → U.SpectrumIn {p | 0 ≤ p 0}

/-- Positive energy in each Lorentz frame is the spectrum condition. -/
def ConeOfHalf : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (U : PoincareRep H),
    U.SpectrumIn {p | 0 ≤ p 0} → U.SpectrumIn forwardCone

/-- A word moved in Euclidean time by `σ` has the vector `e^{-σH} [F]`. -/
def WordHeat (Label : Type) [AddCommGroup Label] [Module ℂ Label] : Prop :=
  ∀ (S : Schwinger Label) (G : Points Label) (o : Ops Label), Axioms S G o → ∀ (K : Space S o) (U : PoincareRep K.H), Acts K U → U.SpectrumIn forwardCone → ∀ κ, IsHeat κ →
    ∀ σ > 0, ∀ F F', Positive F → Moved (σ • e0) F F' → K.cls F' = Band.smear U (κ σ) (K.cls F)

/-! ## Words are averages of vectors at Euclidean points -/

/-- The word with the labels `V` and the functions `f`. -/
def word {k : ℕ} (V : Fin k → Label) (f : Fin k → Test) : Wd Label := List.ofFn fun j => (V j, f j)

/-- The vectors of the words with the labels `V` are averages of the vectors at Euclidean points. -/
def IsAverage {S : Schwinger Label} {o : Ops Label} (K : Space S o) {U : PoincareRep K.H}
    (A : ∀ k, (Fin k → Label) → (Fin k → Fin 4 → ℂ) → U.smooth) {k : ℕ} (V : Fin k → Label) : Prop :=
  ∀ f : Fin k → Test, Positive (word V f) → K.cls (word V f) = ∫ x : Fin k → E4, (∏ j, f j (x j)) • (A k V (euclid x) : K.H)

/-- The matrix element of one more field near the time `τ`, from `Quantized.matrix` for words that are moved by `τ`. -/
def NearShift (Label : Type) [AddCommGroup Label] [Module ℂ Label] : Prop :=
  ∀ (S : Schwinger Label) (G : Points Label) (o : Ops Label), Axioms S G o → ∀ (K : Space S o) (U : PoincareRep K.H) Ω φ, Quantized K U Ω φ → ∀ k (V : Fin (k + 1) → Label),
    ∀ F, Positive F → ∀ f : Fin k → Test, Positive (word (fun j => V j.succ) f) → ∀ τ > 0, (∀ j, ∀ x ∈ tsupport (f j), τ < x 0) →
      ∃ Fτ L, Moved (τ • e0) F Fτ ∧ Positive L ∧ Moved (τ • e0) L (word (fun j => V j.succ) f) ∧
      ∃ δ > 0, ∃ w : ℂ → (Fin 3 → ℝ) → ℂ, ContinuousOn (fun p : ℂ × (Fin 3 → ℝ) => w p.1 p.2) {p | |p.1.im| < δ} ∧
        (∀ y, DifferentiableOn ℂ (fun z => w z y) {z | |z.im| < δ}) ∧
        (∀ h : Test, HasCompactSupport h → ∀ v : U.smooth, (v : K.H) = K.cls L →
          ⟪K.cls Fτ, (φ (V 0) h v : K.H)⟫_ℂ = ∫ x : E4, h x * w (x 0) fun j => x j.succ) ∧
        ∀ h : Test, HasCompactSupport h → (∀ x ∈ tsupport h, |x 0 - τ| < δ) → Positive (word V (Fin.cons h f)) ∧
          ⟪K.cls F, K.cls (word V (Fin.cons h f))⟫_ℂ = ∫ x : E4, h x * w ((x 0 - τ : ℝ) * I) fun j => x j.succ

/-- The same matrix element at real times is an average of vectors at complex points. -/
def NearReal (Label : Type) [AddCommGroup Label] [Module ℂ Label] : Prop :=
  ∀ (S : Schwinger Label) (G : Points Label) (o : Ops Label), Axioms S G o → ∀ (K : Space S o) (U : PoincareRep K.H) Ω φ, Acts K U → Quantized K U Ω φ → Core (raw K U Ω φ) →
    ∀ κ, IsHeat κ → ∀ A, PointField (raw K U Ω φ) κ A → ∀ k (V : Fin (k + 1) → Label), IsAverage K A (fun j => V j.succ) →
      ∀ F Fτ L, Positive F → Positive L → ∀ f : Fin k → Test, Positive (word (fun j => V j.succ) f) → ∀ τ > 0,
        Moved (τ • e0) F Fτ → Moved (τ • e0) L (word (fun j => V j.succ) f) →
        ∀ h : Test, HasCompactSupport h → ∀ v : U.smooth, (v : K.H) = K.cls L →
          ⟪K.cls Fτ, (φ (V 0) h v : K.H)⟫_ℂ = ∫ x : E4, h x * ∫ y : Fin k → E4, (∏ j, f j (y j)) *
            ⟪K.cls F, (A (k + 1) V (Fin.cons (up τ x) (euclid y)) : K.H)⟫_ℂ

/-- Two functions, holomorphic in the time of the first point, that agree at real times agree at imaginary times. No theory. -/
def NearContinue : Prop :=
  ∀ k (B : (Fin (k + 1) → Fin 4 → ℂ) → ℂ), ContinuousOn B (tubeP (k + 1)) → DifferentiableOn ℂ B (tubeP (k + 1)) →
    ∀ f : Fin k → Test, TimeOrdered f → ∀ τ > 0, (∀ j, ∀ x ∈ tsupport (f j), τ < x 0) →
      ∀ δ > 0, ∀ w : ℂ → (Fin 3 → ℝ) → ℂ, ContinuousOn (fun p : ℂ × (Fin 3 → ℝ) => w p.1 p.2) {p | |p.1.im| < δ} →
        (∀ y, DifferentiableOn ℂ (fun z => w z y) {z | |z.im| < δ}) →
        (∀ h : Test, HasCompactSupport h → ∫ x : E4, h x * w (x 0) (fun j => x j.succ) =
          ∫ x : E4, h x * ∫ y : Fin k → E4, (∏ j, f j (y j)) * B (Fin.cons (up τ x) (euclid y))) →
        ∃ δ' > 0, δ' ≤ δ ∧ ∀ h : Test, HasCompactSupport h → (∀ x ∈ tsupport h, |x 0 - τ| < δ') →
          ∫ x : E4, h x * w ((x 0 - τ : ℝ) * I) (fun j => x j.succ) =
            ∫ x : Fin (k + 1) → E4, (h (x 0) * ∏ j, f j (x j.succ)) * B (euclid x)

/-- One more field near the time `τ`, between two words. The matrix element is holomorphic in the time of the field by `Quantized.matrix`, and
at imaginary times it is the Euclidean function. By `PointField.step` the vectors at complex points have the same values at real times. -/
def OneFieldNear (Label : Type) [AddCommGroup Label] [Module ℂ Label] : Prop :=
  ∀ (S : Schwinger Label) (G : Points Label) (o : Ops Label), Axioms S G o → ∀ (K : Space S o) (U : PoincareRep K.H) Ω φ, Acts K U → Quantized K U Ω φ → Core (raw K U Ω φ) →
    ∀ κ, IsHeat κ → ∀ A, PointField (raw K U Ω φ) κ A → ∀ k (V : Fin (k + 1) → Label), IsAverage K A (fun j => V j.succ) →
      ∀ F, Positive F → ∀ f : Fin k → Test, Positive (word (fun j => V j.succ) f) → ∀ τ > 0, (∀ j, ∀ x ∈ tsupport (f j), τ < x 0) →
        ∃ δ > 0, ∀ h : Test, HasCompactSupport h → (∀ x ∈ tsupport h, |x 0 - τ| < δ) → Positive (word V (Fin.cons h f)) ∧
          ⟪K.cls F, K.cls (word V (Fin.cons h f))⟫_ℂ =
            ∫ x : Fin (k + 1) → E4, (h (x 0) * ∏ j, f j (x j.succ)) * ⟪K.cls F, (A (k + 1) V (euclid x) : K.H)⟫_ℂ

/-- One more field at any positive time. The function of the first point is a sum of functions with short supports in time. -/
def OneField (Label : Type) [AddCommGroup Label] [Module ℂ Label] : Prop :=
  ∀ (S : Schwinger Label) (G : Points Label) (o : Ops Label), Axioms S G o → ∀ (K : Space S o) (U : PoincareRep K.H) Ω φ, Acts K U → Quantized K U Ω φ → Core (raw K U Ω φ) →
    ∀ κ, IsHeat κ → ∀ A, PointField (raw K U Ω φ) κ A → ∀ k (V : Fin (k + 1) → Label),
      IsAverage K A (fun j => V j.succ) → IsAverage K A V

end Recon
