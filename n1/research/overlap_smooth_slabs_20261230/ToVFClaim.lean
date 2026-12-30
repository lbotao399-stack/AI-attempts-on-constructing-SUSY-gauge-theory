import ToVJClaim

/-! Euclidean letters encoded by homogeneous labels. The finite decomposition
keeps its original order and includes the complex normalizations. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open GoT GoT.Theory OsReflection FieldReconstruction
namespace GapWords
variable {T : Theory} {L P : Type} {R : Alphabet L} {M : Motion R} {m : ℕ}
  {A : Chart T M P}

structure Frame (A : Chart T M P) (m : ℕ) where
  rows : ∀ p f g, R.rows (A.letter p f) = R.rows (A.letter p g)
  singleton : ∀ p (f : Test), HasCompactSupport f → R.admitted [A.letter p f]
  spatial : ∀ p (x : Fin 3 → ℝ) (f g : Test), (∀ y, g (y + planeEmbed x) = f y) →
    A.letter p g = M.move (planeEmbed x) (A.letter p f)
  part : T.L → Fin m → P
  weight : T.L → Fin m → ℂ
  scale : P → ℂ
  nz : ∀ p, scale p ≠ 0
  pure : ∀ p, (∀ k, part (A.label p) k = p) ∧ ∑ k, weight (A.label p) k = scale p
  expansion : ∀ V, ∑ k, (weight V k / scale (part V k)) • A.label (part V k) = V
  mirror : ∀ V, ∃ π : Equiv.Perm (Fin m), ∀ k,
    weight (T.star V) (π k) = conj (weight V k) * OsReflection.sign (R.rows (A.letter (part V k) 0)) ∧
    ∀ (f g : Test), (∀ t y, g (planeEmbed y + clock (-t)) = conj (f (planeEmbed y + clock t))) →
      A.letter (part (T.star V) (π k)) g = R.flip (A.letter (part V k) f)

def encode (F : Frame A m) (ψ : ℕ → SpaceTest →ₗ[ℂ] Test) : Probes T L where
  length _ := m
  letters n V g k := [A.letter (F.part V k) (ψ n g)]
  coeff _ V _ k := F.weight V k

def Profiles (ψ : ℕ → SpaceTest →ₗ[ℂ] Test) : Prop :=
  (∀ n g, HasCompactSupport (ψ n g)) ∧
  (∀ s : ℝ, 0 < s → ∀ᶠ n in atTop, ∀ g x, x ∈ tsupport (ψ n g) → |x 0| < s) ∧
  ∃ η : ℕ → ℝ → ℝ, Pulse η ∧ (∀ n t, η n (-t) = η n t) ∧
    ∀ g : SpaceTest, HasCompactSupport g → ∀ᶠ n in atTop, Tensor (η n) g (ψ n g)

def ProfileClaim : Prop := ∃ ψ, Profiles ψ

def FrameClaim : Prop :=
  ∀ {T : Theory} {L P : Type} {R : Alphabet L} {M : Motion R} {m : ℕ}
    {A : Chart T M P} (F : Frame A m) {ψ}, Profiles ψ →
    let D := encode F ψ
    SimpleProbes A D ∧ Shrinking R D ∧ ProbeFlip R D ∧ ProbeShift M D

#print axioms GapWords.Frame
#print axioms GapWords.encode
#print axioms GapWords.Profiles
#print axioms GapWords.ProfileClaim
#print axioms GapWords.FrameClaim
end GapWords
