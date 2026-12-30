import CanonicalOSFlow
import CanonicalWords

/-!
# Actual joint-test word translations for the OS consumer

All shifts here act on `Paper.Field` lists and the actual Schwartz joint test.
They preserve the strict half, with no ordering/distinctness restriction inside
it. The analytic input remains explicitly conditional on the canonical reflected
kernel; no finite-cutoff coincident Target identity is inserted.
-/
set_option autoImplicit false
noncomputable section
namespace Step19Prep.Actual
open Step18.Canonical
open scoped NNReal Topology InnerProductSpace

/-- The three spatial directions tangent to the selected coordinate plane. -/
def transverse (axis : Fin 4) : Submodule ℝ Paper.Space where
  carrier := {v | v axis = 0}
  zero_mem' := by simp
  add_mem' := by intro x y hx hy; change x axis + y axis = 0; rw [show x axis = 0 from hx, show y axis = 0 from hy, add_zero]
  smul_mem' := by intro c x hx; change c * x axis = 0; exact mul_eq_zero_of_right c hx

def timeVector (axis : Fin 4) (t : ℝ≥0) : Paper.Space := normalShift axis 0 t

@[simp] theorem timeVector_axis (axis : Fin 4) (t : ℝ≥0) : timeVector axis t axis = t := by
  simp [timeVector]

@[simp] theorem timeVector_zero (axis : Fin 4) : timeVector axis 0 = 0 := by
  ext μ
  simp [timeVector, normalShift]

@[simp] theorem timeVector_add (axis : Fin 4) (s t : ℝ≥0) :
    timeVector axis (s+t) = timeVector axis s + timeVector axis t := by
  ext μ
  by_cases h : μ = axis <;> simp [timeVector, normalShift, h]

def timeShift {axis : Fin 4} {u : ℝ} (t : ℝ≥0) (w : HalfWord axis u) : HalfWord axis u :=
  w.translateNonnegative (timeVector axis t) (by simp)

def spaceShift {axis : Fin 4} {u : ℝ} (v : transverse axis) (w : HalfWord axis u) : HalfWord axis u :=
  w.translateNonnegative v (le_of_eq v.property.symm)

@[simp] theorem timeShift_zero {axis : Fin 4} {u : ℝ} (w : HalfWord axis u) :
    timeShift 0 w = w := by
  simp only [timeShift, timeVector_zero, HalfWord.translateNonnegative_zero]

@[simp] theorem timeShift_add {axis : Fin 4} {u : ℝ} (s t : ℝ≥0) (w : HalfWord axis u) :
    timeShift (s+t) w = timeShift s (timeShift t w) := by
  unfold timeShift
  rw [HalfWord.translateNonnegative_add]
  simp only [timeVector_add]

@[simp] theorem spaceShift_zero {axis : Fin 4} {u : ℝ} (w : HalfWord axis u) :
    spaceShift 0 w = w := by
  exact HalfWord.translateNonnegative_zero w

@[simp] theorem spaceShift_add {axis : Fin 4} {u : ℝ} (v z : transverse axis) (w : HalfWord axis u) :
    spaceShift (v+z) w = spaceShift v (spaceShift z w) := by
  unfold spaceShift
  rw [HalfWord.translateNonnegative_add]
  rfl

@[simp] theorem shifts_commute {axis : Fin 4} {u : ℝ} (t : ℝ≥0)
    (v : transverse axis) (w : HalfWord axis u) :
    timeShift t (spaceShift v w) = spaceShift v (timeShift t w) := by
  unfold timeShift spaceShift
  rw [HalfWord.translateNonnegative_add, HalfWord.translateNonnegative_add]
  congr 1
  exact add_comm _ _

/-- Translations preserve the literal zero-point Schwartz vacuum. -/
@[simp] theorem emptyWord_translate (v : Paper.Space) : emptyWord.translate v = emptyWord := by
  change Word.mk 0 Fin.elim0 (translateTest v emptyTest) = Word.mk 0 Fin.elim0 emptyTest
  congr 1

@[simp] theorem empty_timeShift (axis : Fin 4) (u : ℝ) (t : ℝ≥0) :
    timeShift t (emptyHalfWord axis u) = emptyHalfWord axis u := by
  apply Subtype.ext
  exact emptyWord_translate _

@[simp] theorem empty_spaceShift (axis : Fin 4) (u : ℝ) (v : transverse axis) :
    spaceShift v (emptyHalfWord axis u) = emptyHalfWord axis u := by
  apply Subtype.ext
  exact emptyWord_translate _

/-- Analytic source obligations only. All algebraic action laws are proved above
for actual tests, rather than requested as assumptions from a generic carrier. -/
structure CorrelationInput (axis : Fin 4) (u : ℝ)
    (K : HalfWord axis u → HalfWord axis u → ℂ) where
  time_balance : ∀ s t x y, K (timeShift s x) (timeShift t y) = K x (timeShift (s+t) y)
  space_invariant : ∀ v x y, K (spaceShift v x) (spaceShift v y) = K x y
  diagonal_bound : ∀ w, ∃ B : ℝ, ∀ t, ‖K w (timeShift t w)‖ ≤ B
  time_continuous : ∀ x y, Continuous (fun t => K x (timeShift t y))
  space_continuous : ∀ x y, Continuous (fun v => K x (spaceShift v y))

def CorrelationInput.translations {axis : Fin 4} {u : ℝ}
    {K : HalfWord axis u → HalfWord axis u → ℂ} (h : CorrelationInput axis u K) :
    Paper.CanonicalOS.TranslationInput (HalfWord axis u) (transverse axis) K where
  timeShift := timeShift
  spaceShift := spaceShift
  time_zero := timeShift_zero
  time_add := timeShift_add
  space_zero := spaceShift_zero
  space_add := spaceShift_add
  commute := shifts_commute
  time_balance := h.time_balance
  space_invariant := h.space_invariant
  diagonal_bound := h.diagonal_bound
  time_correlation_continuous := h.time_continuous
  space_correlation_continuous := h.space_continuous

/-- On the same Gram completion selected for the canonical physical source. -/
theorem realize {axis : Fin 4} {u : ℝ}
    {K : HalfWord axis u → HalfWord axis u → ℂ}
    (S : YM.Kernel.Gram K) (h : CorrelationInput axis u K) :
    Nonempty (Paper.CanonicalOS.TranslationFlow S h.translations) :=
  Paper.CanonicalOS.realize_translations S h.translations

end Step19Prep.Actual
