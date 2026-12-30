import Recon.Stmt.Poincare

/-!
# Parts of the nodes about words for `PoincareAction`

`OrbitSmooth` and `OrbitCont` follow from `OrbitGram` and `GramSmooth`. The two frames follow from `OrbitTangent`, `StripDer`, `StripMem` and `GraphClosed`.
`PiecesExist` uses `UnitaryOfGram`. The proofs give these implications as theorems; the parts are not hypotheses of `poincareAction_of_nodes`.
-/

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace Topology

open MeasureTheory Filter Complex Matrix GoT GoT.Theory LatticeGap LatticeDag LatticeDag.Sectors LatticeDag.FieldNodes

namespace Recon

variable {Label : Type} [AddCommGroup Label] [Module ℂ Label]

/-! ## Smooth Gram functions -/

/-- The two matrices and the translation of a motion, as a point of a normed space. -/
abbrev Mot := (Fin 2 → Fin 2 → ℂ) × (Fin 2 → Fin 2 → ℂ) × E4

def mot (A B : SL2) (y : E4) : Mot := (A.1, B.1, y)

/-- The value of an ordered word is a smooth function of the motions, one for each letter. -/
def LetterSmooth (Label : Type) [AddCommGroup Label] [Module ℂ Label] : Prop :=
  ∀ (S : Schwinger Label) (G : Points Label) (o : Ops Label), Axioms S G o → ∀ n (V : Fin n → Label) (f : Fin n → Test), (∀ j, HasCompactSupport (f j)) →
    ∃ Φ : (Fin n → Mot) → ℂ, ∀ (A B : Fin n → SL2) (y : Fin n → E4) (f' : Fin n → Test),
      (∀ j, (A j).1 ∈ unitaryGroup (Fin 2) ℂ ∧ (B j).1 ∈ unitaryGroup (Fin 2) ℂ) →
      (∀ j x x', euc x' = (A j).1 * euc x * (B j).1ᵀ → f' j (x' + y j) = f j x) → TimeOrdered f' →
      ContDiffAt ℝ ∞ Φ (fun j => mot (A j) (B j) (y j)) ∧ S n (fun j => o.rot (A j, B j) (V j)) f' = Φ fun j => mot (A j) (B j) (y j)

/-- An integral over a compact set of variables is smooth in the parameter. -/
def ParamSmooth : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ) (O : Set E) (Q : Set (Fin n → E4)) (h : E → (Fin n → E4) → ℂ), IsOpen O → IsCompact Q →
    ContDiffOn ℝ ∞ (fun p : E × (Fin n → E4) => h p.1 p.2) (O ×ˢ Set.univ) → (∀ p ∈ O, ∀ x, x ∉ Q → h p x = 0) →
    ContDiffOn ℝ ∞ (fun p => ∫ x, h p x) O

/-- The scalar product of two moved words is a smooth function of the two motions. -/
def OrbitGram (Label : Type) [AddCommGroup Label] [Module ℂ Label] : Prop :=
  ∀ (S : Schwinger Label) (G : Points Label) (o : Ops Label), Axioms S G o → ∀ (K : Space S o) L F, Positive L → Positive F →
    ∃ Φ : Mot × Mot → ℂ, ∀ (A B A' B' : SL2) (y y' : E4) L' F', A.1 ∈ unitaryGroup (Fin 2) ℂ → B.1 ∈ unitaryGroup (Fin 2) ℂ →
      A'.1 ∈ unitaryGroup (Fin 2) ℂ → B'.1 ∈ unitaryGroup (Fin 2) ℂ → Rigid o A B y L L' → Rigid o A' B' y' F F' → Positive L' → Positive F' →
      ContDiffAt ℝ ∞ Φ (mot A B y, mot A' B' y') ∧ ⟪K.cls L', K.cls F'⟫_ℂ = Φ (mot A B y, mot A' B' y')

/-- A family of vectors with a smooth Gram function is smooth. No words. -/
def GramSmooth : Prop :=
  ∀ (E H : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (O : Set E) (v : E → H), IsOpen O → ContDiffOn ℝ ∞ (fun p : E × E => ⟪v p.1, v p.2⟫_ℂ) (O ×ˢ O) → ContDiffOn ℝ ∞ v O

/-- The derivative of a moved word depends only on the first derivative of the motion, and it is linear in it. -/
def OrbitTangent (Label : Type) [AddCommGroup Label] [Module ℂ Label] : Prop :=
  ∀ (S : Schwinger Label) (G : Points Label) (o : Ops Label), Axioms S G o → ∀ (K : Space S o) F, Positive F → ∀ (A B : Fin 3 → ℝ → SL2) (y : Fin 3 → ℝ → E4) (Ft : Fin 3 → ℝ → Wd Label) (a b : ℝ),
    (∀ i, (∀ j k, ContDiff ℝ ∞ fun t => (A i t).1 j k) ∧ (∀ j k, ContDiff ℝ ∞ fun t => (B i t).1 j k) ∧ ContDiff ℝ ∞ (y i)) →
    (∀ i t, (A i t).1 ∈ unitaryGroup (Fin 2) ℂ ∧ (B i t).1 ∈ unitaryGroup (Fin 2) ℂ) → (∀ i, A i 0 = 1 ∧ B i 0 = 1 ∧ y i 0 = 0) →
    (∀ i t, Rigid o (A i t) (B i t) (y i t) F (Ft i t)) →
    (∀ j k, deriv (fun t => (A 0 t).1 j k) 0 = a * deriv (fun t => (A 1 t).1 j k) 0 + b * deriv (fun t => (A 2 t).1 j k) 0) →
    (∀ j k, deriv (fun t => (B 0 t).1 j k) 0 = a * deriv (fun t => (B 1 t).1 j k) 0 + b * deriv (fun t => (B 2 t).1 j k) 0) →
    deriv (y 0) 0 = a • deriv (y 1) 0 + b • deriv (y 2) 0 →
    deriv (fun t => K.cls (Ft 0 t)) 0 = a • deriv (fun t => K.cls (Ft 1 t)) 0 + b • deriv (fun t => K.cls (Ft 2 t)) 0

/-! ## Abstract tools -/

/-- Two total families with the same scalar products are related by a unitary operator. -/
def UnitaryOfGram : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (ι : Type) (x y : ι → H),
    Dense (Submodule.span ℂ (Set.range x) : Set H) → Dense (Submodule.span ℂ (Set.range y) : Set H) → (∀ i j, ⟪x i, x j⟫_ℂ = ⟪y i, y j⟫_ℂ) →
    ∃ U : H ≃ₗᵢ[ℂ] H, ∀ i, U (x i) = y i

/-- The graph of the generator of a one-parameter group is closed. -/
def GraphClosed : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (F : Flow H),
    IsClosed {p : H × H | HasDerivAt (fun t => F.u t p.1) p.2 0}

/-- A holomorphic function in a strip that is in a closed subspace at small imaginary points is in it at real points. -/
def StripMem : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (D : Submodule ℂ E), IsClosed (D : Set E) → ∀ δ > (0 : ℝ), ∀ q : ℂ → E,
    DifferentiableOn ℂ q {z | |z.im| < δ} → (∀ s : ℝ, |s| < δ → q (s * I) ∈ D) → ∀ t : ℝ, q t ∈ D

/-- The derivative in a second parameter of holomorphic functions is holomorphic. -/
def HoloDer : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (F : Flow H) (c : ℝ × ℝ → H), ∀ δ > (0 : ℝ),
    ContDiffOn ℝ ∞ c (Set.Ioo (-δ) δ ×ˢ Set.Ioo (-δ) δ) →
    (∀ ε ∈ Set.Ioo (-δ) δ, DifferentiableOn ℂ (fun z : ℂ => F.u z.re (c (z.im, ε))) {z | |z.im| < δ}) →
    DifferentiableOn ℂ (fun z : ℂ => F.u z.re (deriv (fun ε => c (z.im, ε)) 0)) {z | |z.im| < δ}

/-- The derivatives of a moved word are continued along the boosts and along the time translations. -/
def StripDer (Label : Type) [AddCommGroup Label] [Module ℂ Label] : Prop :=
  ∀ (S : Schwinger Label) (G : Points Label) (o : Ops Label), Axioms S G o → ∀ (K : Space S o) (P : Pieces K) F, Positive F → ∀ (A B : ℝ → SL2) (y : ℝ → E4) (Fe : ℝ → Wd Label),
    (∀ j k, ContDiff ℝ ∞ fun t => (A t).1 j k) → (∀ j k, ContDiff ℝ ∞ fun t => (B t).1 j k) → ContDiff ℝ ∞ y →
    (∀ t, (A t).1 ∈ unitaryGroup (Fin 2) ℂ ∧ (B t).1 ∈ unitaryGroup (Fin 2) ℂ) → A 0 = 1 ∧ B 0 = 1 ∧ y 0 = 0 →
    (∀ t, Rigid o (A t) (B t) (y t) F (Fe t)) →
    (∀ (C C' : ℝ → SL2) (Fb : ℝ × ℝ → Wd Label), (∀ t : ℝ, (C t).1 = boost 2 (t * I) ∧ (C' t).1 = (C t).1ᵀ) →
      (∀ p, Turned o (C p.1) (C' p.1) (Fe p.2) (Fb p)) → ∃ δ > (0 : ℝ), (∀ p : ℝ × ℝ, |p.1| < δ → |p.2| < δ → Positive (Fb p)) ∧
        DifferentiableOn ℂ (fun z : ℂ => P.B.u z.re (deriv (fun ε => K.cls (Fb (z.im, ε))) 0)) {z | |z.im| < δ}) ∧
    ∀ Fb : ℝ × ℝ → Wd Label, (∀ p, Moved (p.1 • e0) (Fe p.2) (Fb p)) → ∃ δ > (0 : ℝ), (∀ p : ℝ × ℝ, |p.1| < δ → |p.2| < δ → Positive (Fb p)) ∧
        DifferentiableOn ℂ (fun z : ℂ => P.T.u z.re (deriv (fun ε => K.cls (Fb (z.im, ε))) 0)) {z | |z.im| < δ}

end Recon
