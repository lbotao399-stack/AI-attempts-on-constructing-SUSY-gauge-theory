import XuGap.WordBump
import XuGap.EuclideanSpectators

/-!
# Detecting point fields by smooth exterior tests alone

Each actual exterior insertion contributes four displacement coordinates.
A free step carries no coordinates. The centered value of the separated
Schwinger function is the ordered damped word matrix element.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
variable {I : Type} {C : MultipletChart Z F}

open Metric
open scoped ContDiff ENat

def wordVariables {κ : Type} : List (EuclideanLetter κ) → ℕ
  | [] => 0
  | none :: l => wordVariables l
  | some _ :: l => 4 + wordVariables l

abbrev WordPairSpace (l r : List (EuclideanLetter ι)) :=
  WordDomain (wordVariables l + wordVariables r)

structure SmoothSpectators (C : MultipletChart Z F) (I : Type) where
  eval : I → V →ₗ[ℂ] ℂ
  radius : List (EuclideanLetter ι) → List (EuclideanLetter ι) → ℝ
  pos : ∀ l r, 0 < radius l r
  value : ∀ l r : List (EuclideanLetter ι), V → WordPairSpace l r → ℂ
  regular : ∀ l r v, ContinuousOn (value l r v) (ball 0 (radius l r))
  center : ∀ l r v, value l r v 0 =
    C.point v (J.buffered (Z.euclideanWord l)) (J.buffered (Z.euclideanWord r))
  smeared : ∀ l r (φ : WordPairSpace l r → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
    tsupport φ ⊆ ball 0 (radius l r) →
      ∃ i, ∀ v, eval i v = ∫ x, φ x • value l r v x

variable (E : SmoothSpectators C I)

theorem SmoothSpectators.buffered_eq {v w : V} (h : ∀ i, E.eval i v = E.eval i w)
    (l r : List (EuclideanLetter ι)) :
    C.point v (J.buffered (Z.euclideanWord l)) (J.buffered (Z.euclideanWord r)) =
    C.point w (J.buffered (Z.euclideanWord l)) (J.buffered (Z.euclideanWord r)) := by
  rw [← E.center,← E.center]
  apply tendsto_nhds_unique (wordBump_average (E.pos l r) (E.regular l r v))
  apply (wordBump_average (E.pos l r) (E.regular l r w)).congr'
  filter_upwards [wordBump_small (wordVariables l + wordVariables r) (E.pos l r)] with j hj
  obtain ⟨i,hi⟩ := E.smeared l r _ (ContDiffBump.contDiff_normed _)
    (ContDiffBump.hasCompactSupport_normed _) hj
  exact (hi w).symm.trans ((h i).symm.trans (hi v))

variable [MeasurableSpace Λ] {B : SpinKinematics Z.action} {R : PointLorentz C B}

def SmoothSpectators.separated (P : PointParity R) (k : C.realTests) (kt : C.allTests) :
    Separated I V where
  eval := E.eval
  detects h := by
    apply C.point_ext P k kt
    apply C.total_ext (range Z.euclideanWord) Z.euclidean_total
    rintro _ ⟨l,rfl⟩ _ ⟨r,rfl⟩
    exact E.buffered_eq h l r

#print axioms XuGap.SmoothSpectators.buffered_eq

end XuGap
