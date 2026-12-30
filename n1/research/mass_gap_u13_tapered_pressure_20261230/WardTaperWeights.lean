import XuGap.WardTaperDiagonal

/-!
# Strictly positive comparison masses, allowing every old mass to be zero
-/

noncomputable section
open scoped Matrix BigOperators ComplexOrder ComplexConjugate
open XuGap.WardGram
namespace XuGap.WardTaper

variable {I : Type*} [Fintype I] [DecidableEq I]

def width (a h : I → ℝ) (i : I) := Real.sqrt ((1-a i) * h i)
def slope (a h : I → ℝ) (i : I) := (1-a i)/width a h i
def advance (a h : I → ℝ) (i : I) := a i + (1-a i)*h i
def rem (a : I → ℝ) := diag (fun i => 1-a i)
def root (a : I → ℝ) := diag (fun i => Real.sqrt (a i))
def scale (a h : I → ℝ) := diag (width a h)
def left (a h : I → ℝ) := diag (slope a h)
def right (a h : I → ℝ) := diag (fun i => width a h i / (1-a i))

variable {a h : I → ℝ}
omit [Fintype I] [DecidableEq I] in
theorem width_pos (ha : ∀ i, a i < 1) (hh : ∀ i, 0 < h i) (i : I) :
    0 < width a h i :=
  Real.sqrt_pos.mpr (mul_pos (sub_pos.mpr (ha i)) (hh i))

omit [Fintype I] [DecidableEq I] in
theorem width_sq (ha : ∀ i, a i < 1) (hh : ∀ i, 0 < h i) (i : I) :
    width a h i ^ 2 = (1-a i)*h i :=
  Real.sq_sqrt (mul_pos (sub_pos.mpr (ha i)) (hh i)).le

theorem remainder (ha : ∀ i, 0 ≤ a i) :
    rem a = 1-(root a)ᴴ * root a := by
  rw [rem,root,diag_star,diag_mul]
  ext i j
  by_cases hij : i = j
  · subst j
    simp [diag, ← pow_two,← Complex.ofReal_pow, Real.sq_sqrt (ha i)]
  · simp [diag,hij]

theorem rem_advance (ha : ∀ i, a i < 1) (hh : ∀ i, 0 < h i) :
    rem (advance a h) = rem a - scale a h * scale a h := by
  rw [rem,rem,scale,diag_mul]
  ext i j
  by_cases hij : i = j
  · subst j
    simp [diag,advance, ← pow_two,width_sq ha hh]
    ring
  · simp [diag,hij]

#print axioms XuGap.WardTaper.width
#print axioms XuGap.WardTaper.slope
#print axioms XuGap.WardTaper.advance
#print axioms XuGap.WardTaper.rem
#print axioms XuGap.WardTaper.root
#print axioms XuGap.WardTaper.scale
#print axioms XuGap.WardTaper.left
#print axioms XuGap.WardTaper.right
#print axioms XuGap.WardTaper.width_pos
#print axioms XuGap.WardTaper.width_sq
#print axioms XuGap.WardTaper.remainder
#print axioms XuGap.WardTaper.rem_advance

end XuGap.WardTaper
