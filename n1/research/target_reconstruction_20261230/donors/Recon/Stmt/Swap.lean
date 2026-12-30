import Recon.Stmt.Lorentz

/-!
# Nodes for `Swap`

The function `W` in the tube and the function with two neighbours exchanged have a common continuation `E` near points where the difference of the two
neighbours is real and spacelike (`WedgeExchange`). One Euclidean rotation by a small angle gives `E`: `E p = W (R p)`. The three functions agree, because they agree
at Euclidean points and all sets are convex (`EuclidUnique`). So neither the complex Lorentz group nor the theorem of Bargmann, Hall and Wightman is needed, and
the set (27) of the paper need not be connected. Source: Operators §6, proof of Theorem 3 (b).
-/

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace Topology

open MeasureTheory Filter Complex Matrix GoT GoT.Theory LatticeGap LatticeDag LatticeDag.Sectors LatticeDag.FieldNodes

namespace Recon

variable {Label : Type} [AddCommGroup Label] [Module ℂ Label]

/-! ## Euclidean rotations -/

/-- The rotation by `θ` in the plane of the Euclidean time and the direction `e`, on complex points `z = (i x₄, x)`. -/
def planeRot (e : Fin 3 → ℝ) (θ : ℝ) {n : ℕ} (z : Fin n → Fin 4 → ℂ) : Fin n → Fin 4 → ℂ := fun j =>
  Fin.cons (Real.cos θ * z j 0 + Real.sin θ * I * ∑ s, e s * z j s.succ)
    fun s => z j s.succ + ((Real.cos θ - 1) * ∑ s, e s * z j s.succ + Real.sin θ * I * z j 0) * e s

/-- It is one of the rotations of `RotationClauses`. -/
def PlaneRotation : Prop :=
  ∀ e : Fin 3 → ℝ, ∑ s, e s ^ 2 = 1 → ∀ θ : ℝ, ∃ A B : SL2, A.1 ∈ unitaryGroup (Fin 2) ℂ ∧ B.1 ∈ unitaryGroup (Fin 2) ℂ ∧
    ∀ n (x : Fin n → E4), ∃ x' : Fin n → E4, (∀ j, euc (x' j) = A.1 * euc (x j) * B.1ᵀ) ∧ euclid x' = planeRot e θ (euclid x)

/-! ## The exchange of two neighbours, for functions -/

/-- `s` is the sign of the exchange of the labels `V` and `W`, as in the leaf `Swap`. -/
def Statistics (o : Ops Label) (V W : Label) (s : ℂ) : Prop := (o.par V = V ∧ s = 1) ∨ (o.par V = -V ∧ o.par W = -W ∧ s = -1)

/-- The points `p` with a real difference `p j - p i` in the wedge around `e`, and all other neighbours as in the tube. -/
def atWedge (e : Fin 3 → ℝ) {n : ℕ} (i j : Fin n) : Set (Fin n → Fin 4 → ℂ) := {p |
  (∀ a b : Fin n, a.val + 1 = b.val → a ≠ i → 0 < (p b 0 - p a 0).im ∧ ∑ s : Fin 3, (p b s.succ - p a s.succ).im ^ 2 < (p b 0 - p a 0).im ^ 2) ∧
  (∀ μ, (p j μ - p i μ).im = 0) ∧ |(p j 0 - p i 0).re| < ∑ s : Fin 3, e s * (p j s.succ - p i s.succ).re}

/-- Near a compact set of such points one continuous function gives both orders of the two neighbours. -/
def WedgeExchange (Label : Type) [AddCommGroup Label] [Module ℂ Label] : Prop :=
  ∀ (S : Schwinger Label) (G : Points Label) (o : Ops Label), Axioms S G o → ∀ n (W : (Fin n → Label) → (Fin n → Fin 4 → ℂ) → ℂ), (∀ V, DifferentiableOn ℂ (W V) (tube n)) →
    (∀ V (x : Fin n → E4), (∀ i j, i < j → x i 0 < x j 0) → W V (euclid x) = G n x V) →
    ∀ i j : Fin n, i.val + 1 = j.val → ∀ V s, Statistics o (V i) (V j) s → ∀ e : Fin 3 → ℝ, ∑ s, e s ^ 2 = 1 → ∀ C, IsCompact C → C ⊆ atWedge e i j →
      ∃ N, IsOpen N ∧ C ⊆ N ∧ ∃ E : (Fin n → Fin 4 → ℂ) → ℂ, ContinuousOn E N ∧ (∀ p ∈ N, p ∈ tube n → E p = W V p) ∧
        ∀ p ∈ N, p ∘ Equiv.swap i j ∈ tube n → E p = s * W (V ∘ Equiv.swap i j) (p ∘ Equiv.swap i j)

/-! ## Matrix elements between vectors at complex points. One theory, no words -/

/-- The scalar product of two vectors at complex points is the function in the tube. On the left the points are reflected and in the reversed order. -/
def PointPairing : Prop :=
  ∀ T, Core T → ∀ κ, IsHeat κ → ∀ A, PointField T κ A → ∀ W : ∀ k : ℕ, (Fin k → T.L) → (Fin k → Fin 4 → ℂ) → ℂ, (∀ k V, Continues T V (W k V)) →
    ∀ k m (V : Fin k → T.L) (V' : Fin m → T.L), ∀ z ∈ tubeP k, ∀ z' ∈ tubeP m, ⟪(A k V z : T.H), (A m V' z' : T.H)⟫_ℂ =
      W (k + m) (Fin.append (fun j => T.star (V j.rev)) V') (Fin.append (fun j μ => conj (z j.rev μ)) z')

/-- The matrix element of two fields is a boundary value of the function in the tube. -/
def PairBoundary : Prop :=
  ∀ T, Core T → ∀ κ, IsHeat κ → ∀ A, PointField T κ A → ∀ W : ∀ k : ℕ, (Fin k → T.L) → (Fin k → Fin 4 → ℂ) → ℂ, (∀ k V, Continues T V (W k V)) →
    ∀ k m (V : Fin k → T.L) (V' : Fin m → T.L) (P Q : T.L), ∀ z ∈ tubeP k, ∀ z' ∈ tubeP m, ∀ h g : Test, HasCompactSupport h → HasCompactSupport g →
      Tendsto (fun ε : ℝ => ∫ x : E4, ∫ y : E4, h x * g y * W (k + (m + 1 + 1)) (Fin.append (fun j => T.star (V j.rev)) (Fin.cons P (Fin.cons Q V')))
          (Fin.append (fun j μ => conj (z j.rev μ)) (Fin.cons (up ε x) (upAll ε (Fin.cons (up ε y) (upAll ε z'))))))
        (𝓝[>] 0) (𝓝 ⟪(A k V z : T.H), (T.field P h (T.field Q g (A m V' z')) : T.H)⟫_ℂ)

/-! ## The exchange, for fields -/

/-- `y - x` is in the wedge around `e` for `x` in the support of `h` and `y` in the support of `g`. -/
def InWedge (e : Fin 3 → ℝ) (h g : Test) : Prop := ∀ x ∈ tsupport h, ∀ y ∈ tsupport g, |y 0 - x 0| < ∑ s : Fin 3, e s * (y s.succ - x s.succ)

/-- The exchange between vectors at complex points, for small supports. Both sides are the integral of `E` at real points. -/
def SwapPoints (Label : Type) [AddCommGroup Label] [Module ℂ Label] : Prop :=
  ∀ (S : Schwinger Label) (G : Points Label) (o : Ops Label), Axioms S G o → ∀ (K : Space S o) (U : PoincareRep K.H) Ω φ, Core (raw K U Ω φ) → ∀ κ, IsHeat κ → ∀ A, PointField (raw K U Ω φ) κ A →
    ∀ W : ∀ k : ℕ, (Fin k → Label) → (Fin k → Fin 4 → ℂ) → ℂ, (∀ k V, Continues (raw K U Ω φ) V (W k V)) →
    (∀ k V (x : Fin k → E4), (∀ i j, i < j → x i 0 < x j 0) → W k V (euclid x) = G k x V) →
    ∀ P Q s, Statistics o P Q s → ∀ e : Fin 3 → ℝ, ∑ s, e s ^ 2 = 1 → ∀ h g : Test, HasCompactSupport h → HasCompactSupport g → InWedge e h g →
      ∀ k m (V : Fin k → Label) (V' : Fin m → Label), ∀ z ∈ tubeP k, ∀ z' ∈ tubeP m,
        ⟪(A k V z : K.H), (φ P h (φ Q g (A m V' z')) : K.H)⟫_ℂ = s * ⟪(A k V z : K.H), (φ Q g (φ P h (A m V' z')) : K.H)⟫_ℂ

/-- From small supports and a total set of vectors to all supports at spacelike distance and all smooth vectors. -/
def SwapAll : Prop :=
  ∀ T, Core T → ∀ (D : Set T.U.smooth), Dense (Submodule.span ℂ (T.U.smooth.subtype '' D) : Set T.H) → ∀ (P Q : T.L) (s : ℂ),
    (∀ e : Fin 3 → ℝ, ∑ s, e s ^ 2 = 1 → ∀ h g : Test, HasCompactSupport h → HasCompactSupport g → InWedge e h g → ∀ u ∈ D, ∀ v ∈ D,
      ⟪(u : T.H), (T.field P h (T.field Q g v) : T.H)⟫_ℂ = s * ⟪(u : T.H), (T.field Q g (T.field P h v) : T.H)⟫_ℂ) →
    ∀ h g : Test, Spacelike h g → ∀ v, T.field P h (T.field Q g v) = s • T.field Q g (T.field P h v)

/-! ## Steps for `SwapAll` -/

/-- From a total set of vectors to all smooth vectors, for fixed test functions. -/
def SwapSmooth : Prop :=
  ∀ T, Core T → ∀ (D : Set T.U.smooth), Dense (Submodule.span ℂ (T.U.smooth.subtype '' D) : Set T.H) → ∀ (P Q : T.L) (s : ℂ) (h g : Test),
    (∀ u ∈ D, ∀ v ∈ D, ⟪(u : T.H), (T.field P h (T.field Q g v) : T.H)⟫_ℂ = s * ⟪(u : T.H), (T.field Q g (T.field P h v) : T.H)⟫_ℂ) →
    ∀ v, T.field P h (T.field Q g v) = s • T.field Q g (T.field P h v)

/-- From supports in a wedge to compact supports at spacelike distance, by a finite partition of unity. -/
def SwapCompact : Prop :=
  ∀ (T : Theory) (P Q : T.L) (s : ℂ),
    (∀ e : Fin 3 → ℝ, ∑ s, e s ^ 2 = 1 → ∀ h g : Test, HasCompactSupport h → HasCompactSupport g → InWedge e h g →
      ∀ v, T.field P h (T.field Q g v) = s • T.field Q g (T.field P h v)) →
    ∀ h g : Test, HasCompactSupport h → HasCompactSupport g → Spacelike h g → ∀ v, T.field P h (T.field Q g v) = s • T.field Q g (T.field P h v)

/-- From compact supports to all supports. -/
def SwapLimit : Prop :=
  ∀ T, Core T → ∀ (P Q : T.L) (s : ℂ),
    (∀ h g : Test, HasCompactSupport h → HasCompactSupport g → Spacelike h g → ∀ v, T.field P h (T.field Q g v) = s • T.field Q g (T.field P h v)) →
    ∀ h g : Test, Spacelike h g → ∀ v, T.field P h (T.field Q g v) = s • T.field Q g (T.field P h v)

end Recon
