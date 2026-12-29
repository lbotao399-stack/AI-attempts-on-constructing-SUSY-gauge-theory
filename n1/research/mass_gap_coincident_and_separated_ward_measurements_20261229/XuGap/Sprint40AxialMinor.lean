import XuGap.Sprint40ChiralTrace

/-!
# A finite exterior calculation in four ordered left sources

The even part has six degree-two slots. We keep the full multiplication
rule, including the crossed negative sign. This also works for dependent
physical rows since only the four *tags* are formal generators.
-/

namespace XuGap.Sprint40

variable {K I : Type*} [Field K]

/-- The ordered monomials are 1, 01, 02, 03, 12, 13, 23, 0123. -/
structure Even4 (K : Type*) where
  scalar : K
  c01 : K
  c02 : K
  c03 : K
  c12 : K
  c13 : K
  c23 : K
  top : K

namespace Even4

/-- Multiplication in the even exterior algebra in basis order. -/
def wedge (x y : Even4 K) : Even4 K where
  scalar := x.scalar * y.scalar
  c01 := x.scalar * y.c01 + x.c01 * y.scalar
  c02 := x.scalar * y.c02 + x.c02 * y.scalar
  c03 := x.scalar * y.c03 + x.c03 * y.scalar
  c12 := x.scalar * y.c12 + x.c12 * y.scalar
  c13 := x.scalar * y.c13 + x.c13 * y.scalar
  c23 := x.scalar * y.c23 + x.c23 * y.scalar
  top := x.scalar * y.top + x.top * y.scalar +
    x.c01 * y.c23 - x.c02 * y.c13 + x.c03 * y.c12 +
    x.c12 * y.c03 - x.c13 * y.c02 + x.c23 * y.c01

/-- The contacts are supported among 0,1,2. Their pair products vanish. -/
def remove (s a b : K) : Even4 K := ⟨1, -s, -a, 0, -b, 0, 0, 0⟩

theorem restore (x : Even4 K) (s a b : K) :
    wedge (remove (-s) (-a) (-b)) (wedge (remove s a b) x) = x := by
  cases x
  simp [wedge, remove]
  ring

/-- Tags 0,1,2 have one chirality and 3 the other. At the axial quarter
turn the first three have phase ±i, the last ∓i. -/
def quarter (x : Even4 K) : Even4 K :=
  ⟨x.scalar, -x.c01, -x.c02, x.c03, -x.c12, x.c13, x.c23, -x.top⟩

theorem axialZero [CharZero K] (x : Even4 K) (h : quarter x = x) :
    x.top = 0 ∧ x.c01 = 0 := by
  have e : -x.top = x.top := congrArg Even4.top h
  have f : -x.c01 = x.c01 := congrArg Even4.c01 h
  constructor
  · linear_combination -e / 2
  · linear_combination -f / 2

/-- Restrict the two ordinary fine sources *before* Legendre inversion.
All four mixed color-vector entries vanish after invariant integration. -/
def singlet (z a b c : K) : Even4 K := ⟨z, a, 0, 0, 0, 0, b, c⟩

/-- Factorization into the marked scalar divisor and the normalized source
polynomial. Its source-dependent part squares to zero, hence is its log. -/
theorem factor (z s t q : K) (hz : z ≠ 0) :
    wedge (singlet z 0 t 0) (singlet 1 s 0 (q / z - s * (t / z))) =
      singlet z (s * z) t q := by
  simp [wedge, singlet, mul_comm z s]
  rw [← mul_div_assoc, ← sub_div, mul_div_cancel₀ _ hz]
  ring

theorem logSquare (s u : K) :
    wedge (singlet 0 s 0 u) (singlet 0 s 0 u) = singlet 0 0 0 0 := by
  simp [wedge, singlet]

end Even4

open Even4

variable [DecidableEq I] [CharZero K]

/-- Coefficient-wise axial covariance for the microscopic four tags, at
the original single denominator. The weights stay on the original row
even when the field in a minor is replaced. No gauge symmetry is imposed
on one summand before taking the color sum. -/
structure AxialMinors (D : Read K I) (s : K) where
  raw : I → I → Bool → Even4 K
  top : ∀ i j b, (raw i j b).top = D.Q i j b
  pair : ∀ i j b, (raw i j b).c23 = -D.M j b b
  replace0 : ∀ i b, (raw i i b).c03 = -D.M i b false
  replace1 : ∀ i b, (raw i i b).c13 = -D.M i b true
  axial : ∀ i j b,
    let x := wedge (remove s (contact s i false j b) (contact s i true j b)) (raw i j b)
    quarter x = x

variable {D : Read K I} {s : K}

theorem AxialMinors.selection (m : AxialMinors D s) (i j : I) (b : Bool) :
    centered D s i j b = 0 := by
  have h := (axialZero _ (m.axial i j b)).1
  simp only [wedge, remove, one_mul, zero_mul, add_zero, sub_zero, m.top, m.pair] at h
  by_cases e : i = j
  · subst j
    rw [m.replace0, m.replace1] at h
    unfold centered
    linear_combination h
  · simp only [contact, if_neg e, zero_mul, neg_zero, add_zero, sub_zero] at h
    simp only [centered, contact, if_neg e, zero_mul, add_zero, sub_zero]
    linear_combination h

variable [Fintype I]

/-- The unique top log coefficient of the full singlet, including its
prescribed scalar, from a product identity in the four-tag algebra. -/
theorem singletEntry (m : AxialMinors D s) (z w : K) (hz : z ≠ 0)
    (hs : s * s = 1) (i : I) (u : K)
    (h : wedge (singlet z 0 (-(pairNumerator D + w)) 0) (singlet 1 s 0 u) =
      singlet z (s * z) (-(pairNumerator D + w)) (fourNumerator D i - s * w)) :
    s * u = piece D i / z := by
  have e := congrArg Even4.top h
  simp only [wedge, singlet, zero_mul, zero_add, add_zero, sub_zero] at e
  rw [mul_comm (-(pairNumerator D + w)) s] at e
  rw [(quotientCoefficient D s z w hz i u).mpr e]
  exact localRecovery D s z w hs m.selection i

end XuGap.Sprint40

#print axioms XuGap.Sprint40.Even4.restore
#print axioms XuGap.Sprint40.Even4.axialZero
#print axioms XuGap.Sprint40.Even4.factor
#print axioms XuGap.Sprint40.Even4.logSquare
#print axioms XuGap.Sprint40.AxialMinors.selection
#print axioms XuGap.Sprint40.singletEntry
