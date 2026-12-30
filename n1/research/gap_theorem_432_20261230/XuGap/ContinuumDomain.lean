import XuGap.GradedNet
import XuGap.PointForm
import XuGap.SmoothDomain
import XuGap.Superalgebra

/-!
# The domain and graded field hypotheses of Xu §§3 and C.1

Point forms, compact smears, their adjoints, the two complex charges
and the cyclic states use the same submodule of the vacuum Hilbert
space. The bounded observations below are defined from the closures.
-/

noncomputable section

open MeasureTheory Filter Topology Set

open scoped InnerProductSpace SchwartzMap

namespace XuGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {ι : Type*} {R : UnitResolution H}

abbrev SpaceTest := 𝓢(Momentum, ℂ)

def apart (O V : Set Momentum) : Prop :=
  ∀ x ∈ O, ∀ y ∈ V, 2 * (x 0 - y 0)^2 < ‖x - y‖^2

structure ContinuumFields (R : UnitResolution H) (ι : Type*) where
  susy : Superalgebra R.smooth
  grade : Grading R.smooth
  vacuum : R.smooth
  normalized : ‖(vacuum : H)‖ = 1
  evenVacuum : grade.sign vacuum = vacuum
  oddQ : ∀ i, susy.Q i * grade.core = -(grade.core * susy.Q i)
  oddBar : ∀ i, susy.bar i * grade.core = -(grade.core * susy.bar i)
  parity : ι → Bool
  conjugate : ι → ι
  involutive : Function.Involutive conjugate
  same : ∀ i, parity (conjugate i) = parity i
  form : ι → PointForm R.pieces
  adjoint : ∀ i x u v, (form (conjugate i)).read x u v = star ((form i).read x v u)
  smear : ι → SpaceTest → CoreField R.smooth
  sample : ∀ i (f : SpaceTest), HasCompactSupport (⇑f : Momentum → ℂ) → ∀ u v : R.smooth,
    ⟪(u : H),((smear i f).act v : H)⟫_ℂ = ∫ x, f x * (form i).read x u v
  odd_even : ∀ i f, (smear i f).Homogeneous grade (parity i)
  localPair : ∀ i j (f g : SpaceTest), HasCompactSupport (⇑f : Momentum → ℂ) →
    HasCompactSupport (⇑g : Momentum → ℂ) → apart (tsupport f) (tsupport g) →
    (smear i f).act * (smear j g).act =
    if parity i && parity j then -((smear j g).act * (smear i f).act)
    else (smear j g).act * (smear i f).act

variable (F : ContinuumFields R ι)

def ContinuumFields.fields (O : Set Momentum) : Set (CoreField R.smooth) :=
  {A | ∃ (i : ι) (f : SpaceTest), HasCompactSupport (⇑f : Momentum → ℂ) ∧ tsupport f ⊆ O ∧ A = F.smear i f}

/-- Words are made from actual compact smears, including the empty word. -/
def ContinuumFields.word : List (F.fields univ) → R.smooth
  | [] => F.vacuum
  | A :: l => A.val.act (ContinuumFields.word l)

def ContinuumFields.generated : Submodule ℂ R.smooth :=
  Submodule.span ℂ (range F.word)

def ContinuumFields.cyclic : Prop :=
  ∀ (v : R.smooth) (p : ℕ), ∃ u : ℕ → F.generated,
    Tendsto (fun j => R.pieces.p p ((u j).val - v)) atTop (𝓝 0)

theorem ContinuumFields.cyclic_hilbert (h : F.cyclic) :
    Dense (↑(F.generated.map R.smooth.subtype) : Set H) := by
  apply Dense.of_closure
  apply R.dense.mono
  intro x hx
  let v : R.smooth := ⟨x,hx⟩
  obtain ⟨u,hu⟩ := h v 2
  have ht : Tendsto (fun j => ((u j).val : H)) atTop (𝓝 x) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    apply squeeze_zero (fun _ => norm_nonneg _)
      (fun j => R.norm_bound ((u j).val - v))
    simpa using hu.const_mul 2
  exact mem_closure_of_tendsto ht (Eventually.of_forall fun j => ⟨_,(u j).property,rfl⟩)

end XuGap
