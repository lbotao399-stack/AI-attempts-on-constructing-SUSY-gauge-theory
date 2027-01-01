import XuGap.ChartParity
import XuGap.LogMotion
import XuGap.RestoreKernel
import XuGap.SpinFrame
import XuGap.UnitSeparation

/-!
# The first primitive as one linear map for the entire circle
-/

noncomputable section

open MeasureTheory Filter Topology Set

open scoped InnerProductSpace ComplexConjugate ENNReal Classical

namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}

variable (C : MultipletChart Z F) (e : GapScale) {x y : Spatial}

variable {C} {s a d b f w : V} {u v : WeylPair} {p : Bool} {r t c j : ℝ}
    {T : SpinFrame Z u v}

variable {Ω A B I : Type} [MeasurableSpace Ω]
  [NormedAddCommGroup A] [InnerProductSpace ℂ A] [FiniteDimensional ℂ A]
  [NormedAddCommGroup B] [InnerProductSpace ℂ B] [FiniteDimensional ℂ B]
  {D : AngularExpansion Ω A B} {P : Separated I V} {S : DottedSpin V WeylPair}
  {K : UnitGradient D S P (H →L[ℂ] H)} {L : FinitePart} {n m : ℕ} {z : WeylPair}

def UnitGradient.physical (K : UnitGradient D S P (H →L[ℂ] H))
    (C : MultipletChart Z F) (L : FinitePart) (n : ℕ) :
    WeylPair →ₗ[ℂ] ℝ → H →L[ℂ] H :=
  C.full.comp (S.fundamental K.v + K.angular L) +
    (J.restore n).comp (integratedLinear L K.ray K.lin K.hlin)

theorem UnitGradient.physical_apply (K : UnitGradient D S P (H →L[ℂ] H))
    (C : MultipletChart Z F) (L : FinitePart) (n : ℕ) (z : WeylPair) (c : ℝ) :
    K.physical C L n z c = C.full (S.fundamental K.v z + K.angular L z) c +
      J.restore n ((K.ray z).integrated L) c := rfl

variable {E W I' : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup W] [Module ℂ W]
  {R : RotationFields V} {φ : E →ₗ[ℂ] V →ₗ[ℂ] W}
  {g : DottedFrame S (conj u) R.q} {β : PointBoost R.q}

end XuGap
