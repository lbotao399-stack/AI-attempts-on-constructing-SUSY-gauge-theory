import ToVXClaim

/-! One compact Euclidean test, arbitrary homogeneous labels, and genuine time profiles. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open GoT GoT.Theory OsReflection FieldReconstruction
namespace GapWords
variable {T : Theory} {L P : Type} {R : Alphabet L} {M : Motion R}

def PositiveClaim : Prop :=
  ∀ {T : Theory} {L : Type} {R : Alphabet L} (M : Motion R) (C : ℝ≥0 → Word R → Word R)
    (h : List L → ℂ) (D : Probes T L) (J : SpatialKernel T (Word R)),
    (∀ t w, (C t w).val = translate M (time t) w.val) → Ordered R h →
    (∀ x w, h (translate M x w) = h w) → ContactReads (wordProbes R h D) J →
    Erase R → ∀ U : L → Prop, (∀ t a, U a → U (M.move (time t) a)) →
    (∀ a, U a → (∀ x ∈ R.foot a, 0 < x 0) → Readable M h D a) →
    OrderedColumns (OsReflection.kernel R h) C J (empty R) {b | separated R U b}

structure Chart (T : Theory) (M : Motion R) (P : Type) where
  label : P → T.L
  letter : P → Test → L
  parity : ∀ p f g, R.rows (letter p f) % 2 = R.rows (letter p g) % 2
  support : ∀ p f, R.foot (letter p f) = tsupport f
  shift : ∀ p f t, M.move (time t) (letter p f) = letter p (Deriv.tr (time t) f)

def basic (A : Chart T M P) (a : L) : Prop :=
  ∃ p f, HasCompactSupport (f : Test) ∧ a = A.letter p f

structure Pulse (η : ℕ → ℝ → ℝ) : Prop where
  smooth : ∀ n, ContDiff ℝ ∞ (η n)
  compact : ∀ n, HasCompactSupport (η n)
  pos : ∀ n t, 0 ≤ η n t
  unit : ∀ n, ∫ t, η n t = 1
  shrink : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t, η n t ≠ 0 → |t| < ε

def Tensor (η : ℝ → ℝ) (g : SpaceTest) (f : Test) : Prop :=
  HasCompactSupport f ∧ ∀ t, spatialSlice t f = (η t : ℂ) • g

def SimpleProbes (A : Chart T M P) (D : Probes T L) : Prop :=
  ∀ p, ∃ c : ℂ, c ≠ 0 ∧ ∀ g : SpaceTest, HasCompactSupport g →
    ∃ η : ℕ → ℝ → ℝ, Pulse η ∧ ∀ᶠ n in atTop,
      ∃ f : Test, Tensor (η n) g f ∧
        (∀ k, D.letters n (A.label p) g k = [A.letter p f]) ∧
        ∑ k, D.coeff n (A.label p) g k = c

def Bulk (A : Chart T M P) (h : List L → ℂ) : Prop :=
  ∀ p (τ : ℝ≥0), 0 < τ → ∀ (i u : Word R),
    ∃ d : ℝ → SpaceTest →ₗ[ℂ] ℂ,
      (∀ g : SpaceTest, HasCompactSupport g → ContinuousOn (fun t => d t g) (Ioo 0 (τ : ℝ))) ∧
      ∀ f : Test, HasCompactSupport f → (∀ x : E4, f x ≠ 0 → 0 < x 0 ∧ x 0 < (τ : ℝ)) →
        let e := fun t : ℝ => if 0 < t ∧ t < (τ : ℝ) then d t (spatialSlice t f) else 0
        Integrable e ∧ h (reflected R i.val ++ A.letter p f :: translate M (time τ) u.val) = ∫ t, e t

def TensorClaim : Prop :=
  (∃ η, Pulse η) ∧ ∀ {η}, Pulse η → ∀ n g, HasCompactSupport (g : SpaceTest) →
    ∃ f, Tensor (η n) g f

def SingleClaim : Prop :=
  ∀ {T : Theory} {L P : Type} {R : Alphabet L} {M : Motion R} (A : Chart T M P)
    (C : ℝ≥0 → Word R → Word R) (h : List L → ℂ) (D : Probes T L) (J : SpatialKernel T (Word R)),
    (∀ t w, (C t w).val = translate M (time t) w.val) → Ordered R h →
    (∀ x w, h (translate M x w) = h w) → ContactReads (wordProbes R h D) J →
    Erase R → SimpleProbes A D → Bulk A h →
    OrderedColumns (OsReflection.kernel R h) C J (empty R) {b | separated R (basic A) b}

#print axioms GapWords.PositiveClaim
#print axioms GapWords.Chart
#print axioms GapWords.basic
#print axioms GapWords.Pulse
#print axioms GapWords.Tensor
#print axioms GapWords.SimpleProbes
#print axioms GapWords.Bulk
#print axioms GapWords.TensorClaim
#print axioms GapWords.SingleClaim
end GapWords
