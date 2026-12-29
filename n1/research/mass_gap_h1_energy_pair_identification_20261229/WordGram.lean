import EnergyPair.Panel
import EnergyPair.Moments
import XuGap.EuclideanWord
import XuGap.VectorCovariance

/-!
# Only scalar Gram matrices at integer word times

The two ordinary insertions have the actual even and odd labels of the
chart. Repeating an empty letter advances a word by one Euclidean step.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate Polynomial
namespace XuGap.EnergyPair

set_option maxHeartbeats 700000

abbrev Word (ι : Type) := List (EuclideanLetter ι)
abbrev Mat (ι : Type) := Word ι → Word ι → ℂ

variable {ι : Type}

def atOrigin (i : ι) (w : Word ι) : Word ι := some (i,⟨0,rfl⟩) :: w

def discrepancy (D M : Mat ι) (i j : ι) : Mat ι :=
  fun u v => M u v - (D u (atOrigin i v) + D u (atOrigin j v))

def wordTimes (D : Mat ι) (P : ℕ → ℝ[X]) (n : ℕ) : Mat ι :=
  fun u v => ((P n)^2).sum fun k a =>
    (a : ℂ) * D u (List.replicate k none ++ v)

/-- This hypothesis has no Hilbert-space objects. The list of
observations is finite at every fixed test and approximation order. -/
def matrixBound (D M : Mat ι) (i j : ι) (m : ℕ) (b : ℝ) : Prop :=
  ∃ P : ℕ → ℝ[X], approximates m P ∧
    finiteBounds (discrepancy D M i j) (wordTimes D P) b

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {J : JointSpectrum H} {Λ : Type} [Group Λ] [TopologicalSpace Λ]
    (Z : ContinuumSector J Λ ι)

def gram (Z : ContinuumSector J Λ ι) : Mat ι :=
  fun u v => ⟪Z.euclideanWord u,Z.euclideanWord v⟫_ℂ

theorem pad (v : Word ι) (k : ℕ) :
    Z.euclideanWord (List.replicate k none ++ v) = (J.buffer^k) (Z.euclideanWord v) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ,List.cons_append,ContinuumSector.euclideanWord,ih,pow_succ']
    rfl

theorem times_entry (P : ℕ → ℝ[X]) (n : ℕ) (u v : Word ι) :
    wordTimes (gram Z) P n u v =
      ⟪Z.euclideanWord u,J.read (momentSymbol (P n ^ 2)) (Z.euclideanWord v)⟫_ℂ := by
  simp only [wordTimes,gram,pad]
  exact moment_identity J _ _ _

theorem times_limit {P : ℕ → ℝ[X]} {m : ℕ} (h : approximates m P) (a : Word ι →₀ ℂ) :
    Tendsto (fun n => (testMatrix (wordTimes (gram Z) P n) a a).re)
      atTop (𝓝 (‖heat J m (linearWord Z.euclideanWord a)‖^2)) := by
  refine ((strong_time J h (linearWord Z.euclideanWord a)).norm.pow 2).congr'
    (Eventually.of_forall fun n => ?_)
  change _ = (testMatrix (wordTimes (gram Z) P n) a a).re
  rw [show wordTimes (gram Z) P n = _ from
    funext fun u => funext (times_entry Z P n u),test_identity,square_time]

variable {Z} {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {F : PointMultiplet Z.fields.susy V τ} (C : MultipletChart Z F)

def originRead (C : MultipletChart Z F) (a : V) : H →L[ℂ] H :=
  euclideanInsert (Z.fields.form (C.label false a)) 0 +
  euclideanInsert (Z.fields.form (C.label true a)) 0

theorem origin_entry (a : V) (x y : H) :
    ⟪x,originRead C a y⟫_ℂ = C.point a (J.buffered x) (J.buffered y) := by
  rw [originRead,ContinuousLinearMap.add_apply,inner_add_right,
    euclideanInsert_element,euclideanInsert_element]
  rfl

theorem matrix_criterion {M : Mat ι} {Q : H →L[ℂ] H}
    (pair : ∀ l r, M l r = ⟪Z.euclideanWord l,Q (Z.euclideanWord r)⟫_ℂ)
    (a : V) (m : ℕ) (b : ℝ) :
    matrixBound (gram Z) M (C.label false a) (C.label true a) m b ↔
      0 ≤ b ∧ ∀ x ∈ Submodule.span ℂ (range Z.euclideanWord),
      ∀ y ∈ Submodule.span ℂ (range Z.euclideanWord),
      ‖⟪x,Q y⟫_ℂ - C.point a (J.buffered x) (J.buffered y)‖ ≤
        ‖heat J m x‖ * (b * ‖heat J m y‖) := by
  have h (u v : Word ι) :
      discrepancy (gram Z) M (C.label false a) (C.label true a) u v =
      ⟪Z.euclideanWord u,(Q - originRead C a) (Z.euclideanWord v)⟫_ℂ := by
    rw [discrepancy,pair,ContinuousLinearMap.sub_apply,inner_sub_right,
      originRead,ContinuousLinearMap.add_apply,inner_add_right]
    rfl
  have eq (P : ℕ → ℝ[X]) (hp : approximates m P) :=
    span_criterion (b := b) h (times_limit Z hp)
  simp only [ContinuousLinearMap.sub_apply,inner_sub_right,origin_entry] at eq
  constructor
  · rintro ⟨P,hp,hP⟩
    exact (eq P hp).mp hP
  · intro w
    obtain ⟨P,hp⟩ := polynomials m
    exact ⟨P,hp,(eq P hp).mpr w⟩

#print axioms XuGap.EnergyPair.Word
#print axioms XuGap.EnergyPair.Mat
#print axioms XuGap.EnergyPair.atOrigin
#print axioms XuGap.EnergyPair.discrepancy
#print axioms XuGap.EnergyPair.wordTimes
#print axioms XuGap.EnergyPair.matrixBound
#print axioms XuGap.EnergyPair.gram
#print axioms XuGap.EnergyPair.pad
#print axioms XuGap.EnergyPair.times_entry
#print axioms XuGap.EnergyPair.times_limit
#print axioms XuGap.EnergyPair.originRead
#print axioms XuGap.EnergyPair.origin_entry
#print axioms XuGap.EnergyPair.matrix_criterion

end XuGap.EnergyPair
