import Paper.Target

/-!
# Canonical physical test words for Step18

Source pin: overlap_schedule_reflection_dec26.md, blob
`beb174559c379ad9e4ffc9b8e89671e49aeee1ba`, (13)--(14), and
Translations blob `5f988c639db34254db83b538ce41e709b3d2a66e`, (8)--(10).
This file uses the actual `Paper.Field` and `Paper.Space`, but does NOT identify
`Paper.conjugation` with Euclidean reflection coefficients. The latter include
spin/clover conventions and must be supplied separately. No positivity is assumed
or proved here. Tests are joint Schwartz functions, retaining every within-half
collision. `Paper.TimeOrdered` is not used.
-/

open scoped SchwartzMap Topology ContDiff
open Complex
namespace Step18.Canonical
noncomputable section

abbrev Configuration (k : ℕ) := Fin k → Paper.Space
abbrev JointTest (k : ℕ) := 𝓢(Configuration k, ℂ)

/-- An actual physical field list with one joint test, not just factorized tests. -/
structure Word where
  length : ℕ
  labels : Fin length → Paper.Field
  test : JointTest length

/-- Strict half support; notably no ordering or distinctness of points in a half. -/
def Word.Positive (w : Word) (axis : Fin 4) (u : ℝ) : Prop :=
  ∀ x ∈ tsupport w.test, ∀ j, u < x j axis

abbrev HalfWord (axis : Fin 4) (u : ℝ) := {w : Word // w.Positive axis u}

/-- The true constant vacuum test on the zero-point configuration space. -/
def emptyTest : JointTest 0 where
  toFun := fun _ => 1
  smooth' := contDiff_const
  decay' := by
    intro k n
    refine ⟨‖iteratedFDeriv ℝ n (fun _ : Configuration 0 => (1:ℂ)) 0‖, ?_⟩
    intro x
    have hx : x = 0 := Subsingleton.elim _ _
    subst x
    cases k with
    | zero => simp only [pow_zero, one_mul, le_refl]
    | succ k => simp only [norm_zero, zero_pow (Nat.succ_ne_zero k), zero_mul]; exact norm_nonneg _

def emptyWord : Word := ⟨0, Fin.elim0, emptyTest⟩

@[simp] theorem emptyWord_positive (axis : Fin 4) (u : ℝ) :
    emptyWord.Positive axis u := by
  intro x hx j
  exact Fin.elim0 j

def emptyHalfWord (axis : Fin 4) (u : ℝ) : HalfWord axis u :=
  ⟨emptyWord, emptyWord_positive axis u⟩

/-- Linear coordinate reflection through the origin. -/
def flip (axis : Fin 4) (x : Paper.Space) : Paper.Space :=
  WithLp.toLp 2 fun μ => if μ = axis then -x μ else x μ

@[simp] theorem flip_apply (axis : Fin 4) (x : Paper.Space) (μ : Fin 4) :
    flip axis x μ = if μ = axis then -x μ else x μ := rfl

@[simp] theorem flip_flip (axis : Fin 4) (x : Paper.Space) :
    flip axis (flip axis x) = x := by
  ext μ
  by_cases h : μ = axis <;> simp [flip, h]

/-- Reflection through `x_axis = u`. -/
def reflectPoint (axis : Fin 4) (u : ℝ) (x : Paper.Space) : Paper.Space :=
  WithLp.toLp 2 fun μ => if μ = axis then 2*u-x μ else x μ

@[simp] theorem reflectPoint_apply (axis : Fin 4) (u : ℝ) (x : Paper.Space) (μ : Fin 4) :
    reflectPoint axis u x μ = if μ = axis then 2*u-x μ else x μ := rfl

@[simp] theorem reflectPoint_reflectPoint (axis : Fin 4) (u : ℝ) (x : Paper.Space) :
    reflectPoint axis u (reflectPoint axis u x) = x := by
  ext μ
  by_cases h : μ = axis <;> simp [reflectPoint, h]

/-- A normal displacement taking plane `u` to plane `q`. -/
def normalShift (axis : Fin 4) (u q : ℝ) : Paper.Space :=
  WithLp.toLp 2 fun μ => if μ = axis then q-u else 0

@[simp] theorem normalShift_apply (axis : Fin 4) (u q : ℝ) (μ : Fin 4) :
    normalShift axis u q μ = if μ = axis then q-u else 0 := rfl

/-- Exact point version of Translations (10), not an oblique-plane rotation. -/
theorem reflectPoint_normalShift (axis : Fin 4) (u q : ℝ) (x : Paper.Space) :
    reflectPoint axis q (x + normalShift axis u q) =
      reflectPoint axis u x + normalShift axis u q := by
  ext μ
  by_cases h : μ = axis <;> simp [reflectPoint, normalShift, h] <;> ring

/-- Reversal of the complete external list occurs in addition to coordinate reflection. -/
def reverseReflect {k : ℕ} (axis : Fin 4) (u : ℝ) (x : Configuration k) : Configuration k :=
  fun j => reflectPoint axis u (x j.rev)

@[simp] theorem reverseReflect_involutive {k : ℕ} (axis : Fin 4) (u : ℝ) (x : Configuration k) :
    reverseReflect axis u (reverseReflect axis u x) = x := by
  funext j
  simp [reverseReflect]

def reverseFlipLinear (k : ℕ) (axis : Fin 4) : Configuration k ≃ₗ[ℝ] Configuration k where
  toFun := fun x j => flip axis (x j.rev)
  invFun := fun x j => flip axis (x j.rev)
  left_inv := by intro x; funext j; simp
  right_inv := by intro x; funext j; simp
  map_add' := by
    intro x y; funext j; ext μ
    by_cases h : μ = axis <;> simp [flip, h] <;> ring
  map_smul' := by
    intro a x; funext j; ext μ
    by_cases h : μ = axis <;> simp [flip, h]

def reverseFlipCLE (k : ℕ) (axis : Fin 4) : Configuration k ≃L[ℝ] Configuration k :=
  (reverseFlipLinear k axis).toContinuousLinearEquiv

@[simp] theorem reverseFlipCLE_apply {k : ℕ} (axis : Fin 4) (x : Configuration k) (j : Fin k) :
    reverseFlipCLE k axis x j = flip axis (x j.rev) := rfl

/-- Pullback by list-reversing affine reflection on the full joint Schwartz test. -/
def reflectTest {k : ℕ} (axis : Fin 4) (u : ℝ) (f : JointTest k) : JointTest k :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (reverseFlipCLE k axis)
    (SchwartzMap.compSubConstCLM ℂ (fun _ => normalShift axis (2*u) 0) f)

@[simp] theorem reflectTest_apply {k : ℕ} (axis : Fin 4) (u : ℝ)
    (f : JointTest k) (x : Configuration k) :
    reflectTest axis u f x = f (reverseReflect axis u x) := by
  change f _ = f _
  congr 1
  funext j
  ext μ
  by_cases h : μ = axis <;> simp [reverseReflect, reflectPoint, normalShift, h] <;> ring

/-- Anti-linear physical test action. Spin/field coefficients are not hidden in this map. -/
def reflectedTest {k : ℕ} (axis : Fin 4) (u : ℝ) (f : JointTest k) : JointTest k :=
  SchwartzMap.postcompCLM Complex.conjCLE.toContinuousLinearMap (reflectTest axis u f)

@[simp] theorem reflectedTest_apply {k : ℕ} (axis : Fin 4) (u : ℝ)
    (f : JointTest k) (x : Configuration k) :
    reflectedTest axis u f x = star (f (reverseReflect axis u x)) := by
  simp [reflectedTest]

@[simp] theorem reflectedTest_involutive {k : ℕ} (axis : Fin 4) (u : ℝ) (f : JointTest k) :
    reflectedTest axis u (reflectedTest axis u f) = f := by
  ext x
  simp

def translateTest {k : ℕ} (v : Paper.Space) (f : JointTest k) : JointTest k :=
  SchwartzMap.compSubConstCLM ℂ (fun _ => v) f

@[simp] theorem translateTest_apply {k : ℕ} (v : Paper.Space) (f : JointTest k)
    (x : Configuration k) : translateTest v f x = f (fun j => x j-v) := rfl

/-- The exact test-level intertwining includes complex conjugation and order reversal. -/
theorem reflectedTest_translate_normal {k : ℕ} (axis : Fin 4) (u q : ℝ) (f : JointTest k) :
    reflectedTest axis q (translateTest (normalShift axis u q) f) =
      translateTest (normalShift axis u q) (reflectedTest axis u f) := by
  ext x
  simp only [reflectedTest_apply, translateTest_apply]
  congr 2
  funext j
  ext μ
  by_cases h : μ = axis <;> simp [reverseReflect, reflectPoint, normalShift, h] <;> ring

def Word.translate (w : Word) (v : Paper.Space) : Word :=
  ⟨w.length, w.labels, translateTest v w.test⟩

/-- Strict half support is transported to any real offset of the same coordinate plane. -/
theorem Word.positive_translate_normal (w : Word) (axis : Fin 4) (u q : ℝ)
    (hw : w.Positive axis u) : (w.translate (normalShift axis u q)).Positive axis q := by
  intro x hx j
  have hh : (fun i => x i - normalShift axis u q) ∈ tsupport w.test := by
    change x ∈ tsupport (fun y : Configuration w.length => w.test (fun i => y i - normalShift axis u q)) at hx
    exact tsupport_comp_subset_preimage w.test
      (f := fun y : Configuration w.length => fun i => y i - normalShift axis u q) (by fun_prop) hx
  have hp := hw _ hh j
  simp [normalShift] at hp
  linarith

def HalfWord.translateNormal {axis : Fin 4} {u : ℝ} (w : HalfWord axis u) (q : ℝ) :
    HalfWord axis q :=
  ⟨w.val.translate (normalShift axis u q), w.val.positive_translate_normal axis u q w.property⟩

@[simp] theorem translateTest_zero {k : ℕ} (f : JointTest k) : translateTest 0 f = f := by
  ext x
  simp

@[simp] theorem translateTest_add {k : ℕ} (v z : Paper.Space) (f : JointTest k) :
    translateTest v (translateTest z f) = translateTest (v+z) f := by
  ext x
  simp only [translateTest_apply]
  congr 1
  funext j
  abel

@[simp] theorem Word.translate_zero (w : Word) : w.translate 0 = w := by
  cases w
  simp [Word.translate]

@[simp] theorem Word.translate_add (w : Word) (v z : Paper.Space) :
    (w.translate z).translate v = w.translate (v+z) := by
  cases w
  simp [Word.translate]

/-- Forward normal and arbitrary tangential translations preserve a fixed strict half. -/
theorem Word.positive_translate (w : Word) (axis : Fin 4) (u : ℝ)
    (hw : w.Positive axis u) (v : Paper.Space) (hv : 0 ≤ v axis) :
    (w.translate v).Positive axis u := by
  intro x hx j
  have hh : (fun i => x i-v) ∈ tsupport w.test := by
    change x ∈ tsupport (fun y : Configuration w.length => w.test (fun i => y i-v)) at hx
    exact tsupport_comp_subset_preimage w.test
      (f := fun y : Configuration w.length => fun i => y i-v) (by fun_prop) hx
  have hp := hw _ hh j
  simp only [PiLp.sub_apply] at hp
  linarith

def HalfWord.translateNonnegative {axis : Fin 4} {u : ℝ} (w : HalfWord axis u)
    (v : Paper.Space) (hv : 0 ≤ v axis) : HalfWord axis u :=
  ⟨w.val.translate v, w.val.positive_translate axis u w.property v hv⟩

@[simp] theorem HalfWord.translateNonnegative_zero {axis : Fin 4} {u : ℝ}
    (w : HalfWord axis u) : w.translateNonnegative 0 (by simp) = w := by
  apply Subtype.ext
  exact Word.translate_zero _

@[simp] theorem HalfWord.translateNonnegative_add {axis : Fin 4} {u : ℝ}
    (w : HalfWord axis u) (v z : Paper.Space) (hv : 0 ≤ v axis) (hz : 0 ≤ z axis) :
    (w.translateNonnegative z hz).translateNonnegative v hv =
      w.translateNonnegative (v+z) (by simpa using add_nonneg hv hz) := by
  apply Subtype.ext
  exact Word.translate_add _ _ _


/-- The affine reversed configuration map is continuous in the actual test topology. -/
theorem reverseReflect_continuous (k : ℕ) (axis : Fin 4) (u : ℝ) :
    Continuous (reverseReflect (k:=k) axis u) := by
  have he : reverseReflect (k:=k) axis u =
      fun x => reverseFlipCLE k axis x + fun _ => normalShift axis 0 (2*u) := by
    funext x j
    ext μ
    by_cases h : μ = axis <;> simp [reverseReflect, reflectPoint, normalShift, h] <;> ring
  rw [he]
  fun_prop

/-- Strict positive supports reflect into strict negative supports, with no
condition on relative order or coincident positions within a list. -/
theorem reflectedTest_negative (w : Word) (axis : Fin 4) (u : ℝ)
    (hw : w.Positive axis u) :
    ∀ x ∈ tsupport (reflectedTest axis u w.test), ∀j, x j axis < u := by
  intro x hx j
  have he : (reflectedTest axis u w.test : Configuration w.length → ℂ) =
      star ∘ (w.test ∘ reverseReflect axis u) := by
    funext y
    exact reflectedTest_apply axis u w.test y
  rw [he, tsupport_comp_eq (by simp)] at hx
  have hh := tsupport_comp_subset_preimage w.test
    (reverseReflect_continuous w.length axis u) hx
  have hp := hw _ hh j.rev
  simp [reverseReflect, reflectPoint] at hp
  linarith


end
end Step18.Canonical
