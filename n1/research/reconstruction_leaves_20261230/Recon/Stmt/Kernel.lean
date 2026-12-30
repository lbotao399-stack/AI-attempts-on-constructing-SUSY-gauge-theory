import LatticeDag.Split.Ring.Expansion
import LatticeDag.Neutral.Port
import WardLib.UnitaryMean

/-!
# Statements for the leaf `RegularKernel`

The parts of `Remainder` have names here: `Growth`, `Words`, `InEnergy`.  `phi` is the integrand of the mean over the rotations:
the coordinate `ℓ` of `g⁻¹ D₁(g x, g y; g V, g W)` with `D₁ = Σ Sⱼ dⱼ`, zero outside `Near ρ`.
-/

noncomputable section

open scoped SchwartzMap InnerProductSpace Topology
open MeasureTheory Filter Complex Matrix GoT GoT.Theory GoT.WardLib LatticeGap LatticeGap.Xi Function
open LatticeDag LatticeDag.FieldNodes LatticeDag.Xi LatticeDag.Ring LatticeDag.RingSplit

namespace Recon.Regular

abbrev Coeff (T : Theory) := E4 → E4 → T.L →ₗ[ℂ] T.L →ₗ[ℂ] T.L

/-- Power bounds for the number and the coefficient. -/
def Growth (T : Theory) (ω : Word T.L → ℂ) (κ r : ℝ) (D : Coeff T) (V W : T.L) : Prop :=
  (∃ (C : ℝ) (N : ℕ), ∀ x y, (x, y) ∈ Shape κ r → ∀ c, IsNumber T ω V W x y c → ‖c‖ ≤ C / dist x y ^ N) ∧
  (∀ ℓ : T.L →ₗ[ℂ] ℂ, ∃ (C : ℝ) (N : ℕ), ∀ x y, (x, y) ∈ Shape κ r → ‖ℓ (D x y V W)‖ ≤ C / dist x y ^ N)

/-- The remainder beside a separated word and its rotations. -/
def Words (T : Theory) (ω : Word T.L → ℂ) (δ κ : ℝ) (D : Coeff T) (V W : T.L) : Prop :=
  ∀ l : Word T.L, SepA (tests l) → (∀ f ∈ tests l, (0 : E4) ∉ tsupport f) →
    ∃ C ρ : ℝ, 0 < ρ ∧ ∀ A B : SL2, A.1 ∈ unitary M2 → B.1 ∈ unitary M2 → ∀ l', Turned T A B l l' →
      ∀ x y, (x, y) ∈ Shape κ ρ → ∀ f g e : ℕ → Test, ShrinksTo x f → ShrinksTo y g → ShrinksTo 0 e → ∀ s > 0, ∀ᶠ j in atTop,
        ‖ω ((V, f j) :: (W, g j) :: l') - ω [(V, f j), (W, g j)] * ω l' - ω ((D x y V W, e j) :: l')‖ ≤ C * dist x y ^ δ + s

/-- The remainder in energy norm on the plane of time zero. -/
def InEnergy (T : Theory) (ω : Word T.L → ℂ) (δ : ℝ) (weight : ℕ) (κ r : ℝ) (D : Coeff T) (V W : T.L) : Prop :=
  ∃ C : ℝ, ∀ x y, (x, y) ∈ Shape κ r → x 0 = 0 → y 0 = 0 → ∀ B b c, IsPair T V W x y B → IsPoint T (D x y V W) b →
    IsNumber T ω V W x y c → ∀ v w : T.U.smooth,
      ‖B w v - c * ⟪(w : T.H), (v : T.H)⟫_ℂ - b w v‖ ≤
        C * dist x y ^ δ * ‖(T.U.energy weight w : T.H)‖ * ‖(T.U.energy weight v : T.H)‖

/-- Pairs of different points in the ball of radius `ρ`. -/
def Near (ρ : ℝ) : Set (E4 × E4) := {p | p.1 ≠ p.2 ∧ ‖p.1‖ < ρ ∧ ‖p.2‖ < ρ}

/-- N1. The number is the two-point kernel: continuous, covariant, and equal to the limit of smeared words. -/
def NumberKernel : Prop := ∀ (T : Theory) (K : Ker T.L) (ω : Word T.L → ℂ), Clauses T K → Rep K ω →
  ∃ c : E4 → E4 → T.L →ₗ[ℂ] T.L →ₗ[ℂ] ℂ, (∀ V W x y, x ≠ y → IsNumber T ω V W x y (c x y V W)) ∧
    (∀ V W, ContinuousOn (fun p : E4 × E4 => c p.1 p.2 V W) {p | p.1 ≠ p.2}) ∧
    ∀ A B : SL2, A.1 ∈ unitary M2 → B.1 ∈ unitary M2 → ∀ x y x' y', euc x' = A.1 * euc x * B.1ᵀ → euc y' = A.1 * euc y * B.1ᵀ →
      ∀ V W, c x' y' (T.rot (A, B) V) (T.rot (A, B) W) = c x y V W

/-- N2. Finitely many words away from `0` read off a label of dimension at most `o/2` at the point `0`. -/
def SeparatingWords : Prop := ∀ (T : Theory) (K : Ker T.L) (ω : Word T.L → ℂ), NeutralExp.Base T → Clauses T K → Rep K ω → ∀ o,
  ∃ (N : ℕ) (l : Fin N → Word T.L) (d : Fin N → T.L) (a : Fin N → T.L →ₗ[ℂ] ℂ),
    (∀ j, SepA (tests (l j)) ∧ (∀ f ∈ tests (l j), (0 : E4) ∉ tsupport f) ∧ d j ∈ T.dim o) ∧
    (∀ j U (e : ℕ → Test), ShrinksTo 0 e → Tendsto (fun i => ω ((U, e i) :: l j)) atTop (𝓝 (a j U))) ∧ ∀ U ∈ T.dim o, ∑ j, a j U • d j = U

/-- N3. The mean over `SU(2) × SU(2)` of a continuous function that depends on a parameter. Its invariance is `m_left`, `m_right` (merged, for all functions). -/
def MeanContinuous : Prop := ∀ (X : Type) [MetricSpace X] [LocallyCompactSpace X] (F : X → SL2 × SL2 → ℂ),
  ContinuousOn (fun p : X × (SL2 × SL2) => F p.1 p.2) {p | p.2.1.1 ∈ unitary M2 ∧ p.2.2.1 ∈ unitary M2} →
  (∀ x, Integrable (fun p : E4 × E4 => F x (UnitaryMean.u p.1, UnitaryMean.u p.2)) UnitaryMean.ν) ∧ Continuous fun x => UnitaryMean.m (F x)

/-- N4. One coefficient that is continuous and covariant near `0` and differs by a power from every coefficient with small remainder beside the words.
It does not depend on `κ` or `D'`. From N2 (with `D₁ = Σ S_j d_j`), N3, and the estimate for the rotated words. -/
def RegularCoeff : Prop := ∀ (T : Theory) (K : Ker T.L) (ω : Word T.L → ℂ), NeutralExp.Base T → Clauses T K → Rep K ω → ∀ n m o,
  ∃ (ρ : ℝ) (D : Coeff T), 0 < ρ ∧ (∀ x y, ∀ V ∈ T.dim n, ∀ W ∈ T.dim m, D x y V W ∈ T.dim o) ∧
    (∀ V ∈ T.dim n, ∀ W ∈ T.dim m, ∀ ℓ : T.L →ₗ[ℂ] ℂ, ContinuousOn (fun p : E4 × E4 => ℓ (D p.1 p.2 V W)) (Near ρ)) ∧
    (∀ A B : SL2, A.1 ∈ unitary M2 → B.1 ∈ unitary M2 → ∀ x y x' y', euc x' = A.1 * euc x * B.1ᵀ → euc y' = A.1 * euc y * B.1ᵀ →
      ∀ V ∈ T.dim n, ∀ W ∈ T.dim m, D x' y' (T.rot (A, B) V) (T.rot (A, B) W) = T.rot (A, B) (D x y V W)) ∧
    ∀ (κ δ : ℝ) (D' : Coeff T), 0 < δ → ∀ V ∈ T.dim n, ∀ W ∈ T.dim m, (∀ x y, D' x y V W ∈ T.dim o) → Words T ω δ κ D' V W →
      ∀ ℓ : T.L →ₗ[ℂ] ℂ, ∃ C ρ' : ℝ, 0 < ρ' ∧ ∀ x y, (x, y) ∈ Shape κ ρ' → ‖ℓ (D x y V W - D' x y V W)‖ ≤ C * dist x y ^ δ

/-- The difference of two coefficients is a power, in each coordinate. -/
def Close (T : Theory) (δ κ r : ℝ) (D D' : Coeff T) (V W : T.L) : Prop :=
  ∀ ℓ : T.L →ₗ[ℂ] ℂ, ∃ C : ℝ, ∀ x y, (x, y) ∈ Shape κ r → ‖ℓ (D x y V W - D' x y V W)‖ ≤ C * dist x y ^ δ

/-- N5. From small distances to all of `Shape κ r`: the rest is compact, `D` is continuous there and `D'` is bounded. -/
def CloseAll : Prop := ∀ (T : Theory) (ω : Word T.L → ℂ) (δ κ r ρ : ℝ) (D D' : Coeff T) (V W : T.L), 0 < δ → 0 < r → 0 < ρ → κ * r < ρ →
  (∀ ℓ : T.L →ₗ[ℂ] ℂ, ContinuousOn (fun p : E4 × E4 => ℓ (D p.1 p.2 V W)) (Near ρ)) → Growth T ω κ r D' V W →
  (∀ ℓ : T.L →ₗ[ℂ] ℂ, ∃ C ρ' : ℝ, 0 < ρ' ∧ ∀ x y, (x, y) ∈ Shape κ ρ' → ‖ℓ (D x y V W - D' x y V W)‖ ≤ C * dist x y ^ δ) →
  Close T δ κ r D D' V W

/-- N6. The power bound passes to a close coefficient. -/
def GrowthPass : Prop := ∀ (T : Theory) (ω : Word T.L → ℂ) (δ κ r : ℝ) (D D' : Coeff T) (V W : T.L), 0 < δ → 0 < r →
  Growth T ω κ r D' V W → Close T δ κ r D D' V W → Growth T ω κ r D V W

/-- N7. The remainder beside words passes to a close coefficient, with the number in place of the smeared word. -/
def WordsPass : Prop := ∀ (T : Theory) (K : Ker T.L) (ω : Word T.L → ℂ), NeutralExp.Base T → Clauses T K → Rep K ω →
  ∀ (o : ℕ) (δ κ r : ℝ) (D D' : Coeff T) (V W : T.L), 0 < δ → 0 < r → (∀ x y, D x y V W ∈ T.dim o ∧ D' x y V W ∈ T.dim o) →
  Close T δ κ r D D' V W → Words T ω δ κ D' V W → ∀ c : E4 → E4 → ℂ, (∀ x y, x ≠ y → IsNumber T ω V W x y (c x y)) →
  ∀ l : Word T.L, SepA (tests l) → (∀ f ∈ tests l, (0 : E4) ∉ tsupport f) → ∃ C ρ : ℝ, 0 < ρ ∧ ∀ x y, (x, y) ∈ Shape κ ρ →
    ∀ f g e : ℕ → Test, ShrinksTo x f → ShrinksTo y g → ShrinksTo 0 e → ∀ s > 0, ∀ᶠ j in atTop,
      ‖ω ((V, f j) :: (W, g j) :: l) - c x y * ω l - ω ((D x y V W, e j) :: l)‖ ≤ C * dist x y ^ δ + s

/-- N8. The remainder in energy norm passes, with one larger weight for all labels of dimension at most `o/2`. By `NeutralExp.pointField`. -/
def EnergyPass : Prop := ∀ T : Theory, NeutralExp.Base T → ∀ o weight : ℕ, ∃ weight' : ℕ, ∀ (ω : Word T.L → ℂ) (δ κ r : ℝ) (D D' : Coeff T) (V W : T.L),
  0 < δ → 0 < r → (∀ x y, D x y V W ∈ T.dim o ∧ D' x y V W ∈ T.dim o) → Close T δ κ r D D' V W → InEnergy T ω δ weight κ r D' V W →
  InEnergy T ω δ weight' κ r D V W

/-! ## Parts of `RegularCoeff` -/

/-- Pairs of unitary matrices. -/
def Uni : Set (SL2 × SL2) := {g | g.1.1 ∈ unitary M2 ∧ g.2.1 ∈ unitary M2}

/-- `x ↦ A x Bᵀ` in coordinates. The formula has a meaning for all pairs, it is the rotation for unitary pairs. -/
def mv (g : SL2 × SL2) (x : E4) : E4 :=
  !₂[((g.1.1 * euc x * g.2.1ᵀ) 0 0).re, -((g.1.1 * euc x * g.2.1ᵀ) 0 1).im,
    -((g.1.1 * euc x * g.2.1ᵀ) 0 1).re, -((g.1.1 * euc x * g.2.1ᵀ) 0 0).im]

abbrev Num (T : Theory) := E4 → E4 → T.L →ₗ[ℂ] T.L →ₗ[ℂ] ℂ

/-- `S` is the connected part of the pair beside the word `l`, for points in the ball of radius `ρ`. -/
def IsSignal (T : Theory) (ω : Word T.L → ℂ) (l : Word T.L) (ρ : ℝ) (S : Num T) : Prop :=
  (∀ x y, (x, y) ∈ Near ρ → ∀ V W, ∀ f g : ℕ → Test, ShrinksTo x f → ShrinksTo y g →
    Tendsto (fun j => ω ((V, f j) :: (W, g j) :: l) - ω [(V, f j), (W, g j)] * ω l) atTop (𝓝 (S x y V W))) ∧
  ∀ V W, ContinuousOn (fun p : E4 × E4 => S p.1 p.2 V W) (Near ρ)

open Classical in
def phi (T : Theory) {N : ℕ} (S : Fin N → Num T) (d : Fin N → T.L) (ρ : ℝ) (ℓ : T.L →ₗ[ℂ] ℂ) (V W : T.L) (p : E4 × E4) (g : SL2 × SL2) : ℂ :=
  if p ∈ Near ρ then ∑ j, S j (mv g p.1) (mv g p.2) (T.rot g V) (T.rot g W) * ℓ (T.rot g⁻¹ (d j)) else 0

/-- `D` is the mean of `g⁻¹ D₁(g x, g y; g V, g W)`. -/
def IsMean (T : Theory) {N : ℕ} (S : Fin N → Num T) (d : Fin N → T.L) (ρ : ℝ) (D : Coeff T) : Prop :=
  ∀ x y V W (ℓ : T.L →ₗ[ℂ] ℂ), ℓ (D x y V W) = UnitaryMean.m (phi T S d ρ ℓ V W (x, y))

/-- The integrand is integrable at each pair of points. -/
def PhiInt (T : Theory) {N : ℕ} (S : Fin N → Num T) (d : Fin N → T.L) (ρ : ℝ) : Prop :=
  ∀ ℓ V W p, Integrable (fun q : E4 × E4 => phi T S d ρ ℓ V W p (UnitaryMean.u q.1, UnitaryMean.u q.2)) UnitaryMean.ν

/-- R1. The formula `mv` is the rotation, is isometric, and is continuous in both variables. -/
def Motion : Prop := (∀ g ∈ Uni, ∀ x, euc (mv g x) = g.1.1 * euc x * g.2.1ᵀ ∧ ‖mv g x‖ = ‖x‖) ∧
  Continuous fun p : (SL2 × SL2) × E4 => mv p.1 p.2

/-- R2. The connected part beside a word away from `0` has limits near `0`, bilinear in the labels and continuous in the points. -/
def SignalExists : Prop := ∀ (T : Theory) (K : Ker T.L) (ω : Word T.L → ℂ), Clauses T K → Rep K ω →
  ∀ l : Word T.L, SepA (tests l) → (∀ f ∈ tests l, (0 : E4) ∉ tsupport f) → ∃ ρ : ℝ, 0 < ρ ∧ ∃ S : Num T, IsSignal T ω l ρ S

/-- R3. The integrand is continuous in the points and the rotation together. -/
def PhiContinuous : Prop := ∀ T : Theory, NeutralExp.Base T → ∀ (N : ℕ) (S : Fin N → Num T) (d : Fin N → T.L) (ρ : ℝ),
  (∀ j V W, ContinuousOn (fun p : E4 × E4 => S j p.1 p.2 V W) (Near ρ)) →
  ∀ ℓ V W, ContinuousOn (fun q : (E4 × E4) × (SL2 × SL2) => phi T S d ρ ℓ V W q.1 q.2) (Near ρ ×ˢ Uni)

/-- R4, linearity. The mean exists as a bilinear map with values in the finite-dimensional space that contains all `d j`. -/
def MeanLinear : Prop := ∀ T : Theory, NeutralExp.Base T → ∀ (N : ℕ) (S : Fin N → Num T) (d : Fin N → T.L) (ρ : ℝ) (o : ℕ),
  (∀ j, d j ∈ T.dim o) → PhiInt T S d ρ → ∃ D : Coeff T, (∀ x y V W, D x y V W ∈ T.dim o) ∧ IsMean T S d ρ D

/-- R5, covariance, for all labels and all points. -/
def MeanCovariant : Prop := ∀ (T : Theory) (N : ℕ) (S : Fin N → Num T) (d : Fin N → T.L) (ρ : ℝ) (D : Coeff T), IsMean T S d ρ D →
  ∀ A B : SL2, A.1 ∈ unitary M2 → B.1 ∈ unitary M2 → ∀ x y x' y', euc x' = A.1 * euc x * B.1ᵀ → euc y' = A.1 * euc y * B.1ᵀ →
    ∀ V W, D x' y' (T.rot (A, B) V) (T.rot (A, B) W) = T.rot (A, B) (D x y V W)

/-- Beside one word, `S` at the rotated pair is `a` of the rotated coefficient `D'`, uniformly in the rotation. -/
def TurnedBound (T : Theory) (S : Num T) (a : T.L →ₗ[ℂ] ℂ) (ρ κ δ : ℝ) (D' : Coeff T) (V W : T.L) : Prop :=
  ∃ C ρ' : ℝ, 0 < ρ' ∧ ∀ x y, (x, y) ∈ Shape κ ρ' → (x, y) ∈ Near ρ ∧ ∀ g ∈ Uni,
    ‖S (mv g x) (mv g y) (T.rot g V) (T.rot g W) - a (T.rot g (D' x y V W))‖ ≤ C * dist x y ^ δ

/-- R6, closeness before the mean. The words of the clause are the inverse rotations of `l`. -/
def TurnedClose : Prop := ∀ (T : Theory) (K : Ker T.L) (ω : Word T.L → ℂ), Clauses T K → Rep K ω →
  ∀ l : Word T.L, SepA (tests l) → (∀ f ∈ tests l, (0 : E4) ∉ tsupport f) →
  ∀ a : T.L →ₗ[ℂ] ℂ, (∀ U, ∀ e : ℕ → Test, ShrinksTo 0 e → Tendsto (fun i => ω ((U, e i) :: l)) atTop (𝓝 (a U))) →
  ∀ (ρ : ℝ) (S : Num T), 0 < ρ → IsSignal T ω l ρ S → ∀ (κ δ : ℝ) (D' : Coeff T) (V W : T.L), Words T ω δ κ D' V W → TurnedBound T S a ρ κ δ D' V W

/-- R7, closeness after the mean. -/
def MeanClose : Prop := ∀ T : Theory, NeutralExp.Base T → ∀ (N : ℕ) (S : Fin N → Num T) (d : Fin N → T.L) (a : Fin N → T.L →ₗ[ℂ] ℂ) (ρ : ℝ) (o : ℕ),
  (∀ U ∈ T.dim o, ∑ j, a j U • d j = U) → PhiInt T S d ρ → ∀ D : Coeff T, IsMean T S d ρ D →
  ∀ (κ δ : ℝ) (D' : Coeff T) (V W : T.L), (∀ x y, D' x y V W ∈ T.dim o) → (∀ j, TurnedBound T (S j) (a j) ρ κ δ D' V W) →
    ∀ ℓ : T.L →ₗ[ℂ] ℂ, ∃ C ρ' : ℝ, 0 < ρ' ∧ ∀ x y, (x, y) ∈ Shape κ ρ' → ‖ℓ (D x y V W - D' x y V W)‖ ≤ C * dist x y ^ δ

/-! ## Points beside a word -/

/-- Different points away from the supports of the word `l`. -/
def Away {T : Theory} (l : Word T.L) (m : ℕ) : Set (Fin m → E4) := {x | Injective x ∧ ∀ i, ∀ f ∈ tests l, x i ∉ tsupport f}

/-- N9. `m` fields at points beside a smeared word: the function exists, is continuous, multilinear,
is the density of the smeared words (Fubini), and is their limit. `m = 1` serves N2 and N7, `m = 2` serves N1 (`l = []`) and `SignalExists`. -/
def PointInsert : Prop := ∀ (T : Theory) (K : Ker T.L) (ω : Word T.L → ℂ), Clauses T K → Rep K ω →
  ∀ (m : ℕ) (l : Word T.L), SepA (tests l) → ∃ G : (Fin m → E4) → MultilinearMap ℂ (fun _ : Fin m => T.L) ℂ,
    (∀ V, ContinuousOn (fun x => G x V) (Away l m)) ∧ (l = [] → G = K m) ∧
    (∀ V, ∀ h : Fin m → Test, SepA (tests (List.ofFn (fun i => (V i, h i)) ++ l)) →
      ω (List.ofFn (fun i => (V i, h i)) ++ l) = ∫ x : Fin m → E4, G x V * ∏ i, h i (x i)) ∧
    ∀ x ∈ Away l m, ∀ V, ∀ f : Fin m → ℕ → Test, (∀ i, ShrinksTo (x i) (f i)) →
      Tendsto (fun j => ω (List.ofFn (fun i => (V i, f i j)) ++ l)) atTop (𝓝 (G x V))

end Recon.Regular
