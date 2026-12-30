import OsFiniteIntegral
import OsSpinCone
import OsQuotient

/-!
# The Haar integral on a word equals its original compactly supported representative
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate NNReal
open GoT
namespace OsReflection
variable {L : Type} {R : Alphabet L} {M : Motion R} {S : Space (Word R)}
theorem classes_ext {a b : S.H}
    (m : letI := S.normed
         letI := S.inner
         ∀ w, ⟪vector S w,a⟫_ℂ = ⟪vector S w,b⟫_ℂ) : a = b := by
  letI := S.normed
  letI := S.inner
  apply ext_inner_left ℂ
  intro z
  refine S.dense.induction_on (p := fun y => ⟪y,a⟫_ℂ = ⟪y,b⟫_ℂ) z
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro y
  induction y using generate with
  | zero => simp
  | add u v x y => rw [map_add,inner_add_left,inner_add_left,x,y]
  | scale c v x => rw [map_smul,inner_smul_left,inner_smul_left,x]
  | single w => exact m w

variable [MeasurableSpace rotations] [BorelSpace rotations]

theorem integral_labels {μ : Measure rotations} [μ.IsHaarMeasure]
    {P U W} {h : List L → ℂ} {k : SpinWords M h}
    (e : Realizes (kernel R h) S) (s : Spins k S P U W) (l : IntegralLabels μ k)
    {c : ℝ} (p : 0 < c) (w : Word R) (b : InCone c w) {f : C(rotations,ℂ)}
    (d : FiniteShifts f) :
    letI := S.normed
    letI := S.inner
    spinAverage μ W f (vector S w) ∈ coneSpace S c := by
  letI := S.normed
  letI := S.inner
  letI := S.complete
  obtain ⟨v,q,j⟩ := l c p w b f d
  have a : spinAverage μ W f (vector S w) = S.read v := by
    apply classes_ext (S := S)
    intro u
    rw [average_pair μ s.1.continuous]
    simp only [vector,s.2.1,e.1]
    exact (j u).symm
  rw [a]
  exact sum_inside S c v q

#print axioms OsReflection.classes_ext
#print axioms OsReflection.integral_labels
end OsReflection
