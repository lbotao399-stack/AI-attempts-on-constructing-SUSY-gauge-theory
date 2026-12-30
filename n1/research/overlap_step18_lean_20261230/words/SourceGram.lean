import GradedPhases

/-!
# Actual-source Gram interface, not an arbitrary kernel

The suppliers below isolate two genuine missing instantiations: the Schwartz
external tensor product and the physical Euclidean spin/clover reflection matrix.
No field reflection is silently identified with `Paper.conjugation`.
The canonical hierarchy is a family of continuous linear distributions, including
all contacts. `sourceGram` evaluates this exact family on the explicit reversed,
conjugated, reflected joint test and the second positive-half test.
-/
open scoped SchwartzMap Topology
namespace Step18.Canonical
open Complex
noncomputable section

/-- Canonical hierarchy including its full prescribed contact distributions. -/
abbrev Hierarchy := (k : ℕ) → (Fin k → Paper.Field) → JointTest k →L[ℂ] ℂ

/-- Analytic tensor-product supplier. Its value is fully specified pointwise;
there is no freely chosen pairing or positivity field in this interface. -/
structure JointTensor where
  tensor : {k l : ℕ} → JointTest k → JointTest l → JointTest (k+l)
  tensor_apply : ∀ {k l} (f : JointTest k) (g : JointTest l) (x : Configuration (k+l)),
    tensor f g x = f (fun j => x (Fin.castAdd l j)) * g (fun j => x (Fin.natAdd k j))

/-- Source-specific individual physical-field reflection coefficients. The raw
spinor `i` phase is NOT automatically this matrix: the supplier must use the
physical field-order convention of Reflection (13)--(14). -/
structure LabelReflection where
  coeff : Fin 4 → Paper.Field → Paper.Field → ℂ
  preserves_grade : ∀ axis l m, coeff axis l m ≠ 0 → fieldOdd l = fieldOdd m

/-- The finite expansion of the physical reflected word into actual target labels. -/
def reflectionCoeff (R : LabelReflection) (axis : Fin 4) (w : Word)
    (m : Fin w.length → Paper.Field) : ℂ :=
  ∏ j, R.coeff axis (w.labels j.rev) (m j)

/-- Reversed reflected physical word followed by the unreflected physical word.
The only inputs beyond actual fields/tests are the canonical hierarchy and the
explicit analytic/physical suppliers, not a separately chosen positive kernel. -/
def sourceGram (S : Hierarchy) (P : JointTensor) (R : LabelReflection)
    (axis : Fin 4) (u : ℝ) (w v : Word) : ℂ :=
  ∑ m : Fin w.length → Paper.Field,
    reflectionCoeff R axis w m *
      S (w.length+v.length) (Fin.append m v.labels)
        (P.tensor (reflectedTest axis u w.test) v.test)

/-- Restriction to strict positive halves leaves all within-half collisions. -/
def halfGram (S : Hierarchy) (P : JointTensor) (R : LabelReflection)
    (axis : Fin 4) (u : ℝ) : HalfWord axis u → HalfWord axis u → ℂ :=
  fun w v => sourceGram S P R axis u w.val v.val

@[simp] theorem emptyTest_apply (x : Configuration 0) : emptyTest x = 1 := rfl

@[simp] theorem reflectedTest_empty (axis : Fin 4) (u : ℝ) :
    reflectedTest axis u emptyTest = emptyTest := by
  ext x
  simp

@[simp] theorem JointTensor.empty_empty (P : JointTensor) :
    P.tensor emptyTest emptyTest = emptyTest := by
  ext x
  simp [P.tensor_apply]

@[simp] theorem sourceGram_empty (S : Hierarchy) (P : JointTensor) (R : LabelReflection)
    (axis : Fin 4) (u : ℝ) :
    sourceGram S P R axis u emptyWord emptyWord = S 0 Fin.elim0 emptyTest := by
  have he : (default : Fin 0 → Paper.Field) = Fin.elim0 := Subsingleton.elim _ _
  simp [sourceGram, reflectionCoeff, emptyWord, he]
  congr 2

/-- Normalized physical vacuum is a concrete degree-zero hierarchy input. -/
theorem halfGram_vacuum (S : Hierarchy) (P : JointTensor) (R : LabelReflection)
    (axis : Fin 4) (u : ℝ) (h : S 0 Fin.elim0 emptyTest = 1) :
    halfGram S P R axis u (emptyHalfWord axis u) (emptyHalfWord axis u) = 1 := by
  simpa [halfGram, emptyHalfWord] using h

/-- Nonzero reflection coefficients cannot leak from even to odd field labels. -/
theorem reflectionCoeff_grade (R : LabelReflection) (axis : Fin 4) (w : Word)
    (m : Fin w.length → Paper.Field) (h : reflectionCoeff R axis w m ≠ 0) (j : Fin w.length) :
    fieldOdd (w.labels j.rev) = fieldOdd (m j) := by
  apply R.preserves_grade
  exact (Finset.prod_ne_zero_iff.mp h) j (Finset.mem_univ j)

/-- Exact source profile, making order, conjugation and coordinate reflection inspectable. -/
theorem gramTest_apply (P : JointTensor) (axis : Fin 4) (u : ℝ) (w v : Word)
    (x : Configuration (w.length+v.length)) :
    P.tensor (reflectedTest axis u w.test) v.test x =
      star (w.test (fun j => reflectPoint axis u (x (Fin.castAdd v.length j.rev)))) *
        v.test (fun j => x (Fin.natAdd w.length j)) := by
  rw [P.tensor_apply, reflectedTest_apply]
  rfl

#print axioms sourceGram_empty
#print axioms halfGram_vacuum
#print axioms reflectionCoeff_grade
#print axioms gramTest_apply
end
end Step18.Canonical
