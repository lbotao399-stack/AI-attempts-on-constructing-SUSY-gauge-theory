import Mathlib

/-! Per-block power accounting after marking only the unpaired part.
Use doubled exponents until the last integral comparison. -/
namespace XuGap.ContactLocal

def grade (h j : ℕ) : ℕ := h + (j + 1) / 2

theorem grade_subadd (h j h' j' : ℕ) :
    grade (h + h') (j + j') ≤ grade h j + grade h' j' := by
  unfold grade
  omega

theorem grade_mono (h j h' j' : ℕ) (hh : h ≤ h') (hj : j ≤ j') :
    grade h j ≤ grade h' j' := by
  unfold grade
  omega

def pureCost (h j : ℕ) : ℤ :=
  -2*((h : ℤ) + j) - 2*j + max 0 (8 - ((h : ℤ) + j))

def mixedCost (h j : ℕ) : ℤ :=
  2 - 2*((h : ℤ) + j) - 2*j + max 0 (7 - ((h : ℤ) + j))

theorem pureLarge (h j : ℕ) (hn : 4 ≤ h + j) :
    pureCost h j ≤ -2 * (j : ℤ) := by
  unfold pureCost
  omega

theorem ordinaryPair : pureCost 0 2 = -2 := by decide

theorem vacuumPure (h j hj : ℕ) (hact : hj ≤ j)
    (hcase : (h = 0 ∧ j = 2) ∨ 4 ≤ h + j) :
    pureCost h j ≤ -2 * (grade 0 hj : ℤ) := by
  unfold pureCost grade
  omega

theorem terminal (k h j he je : ℕ) (hh : he ≤ h) (hj : je ≤ j) :
    (min k (h+j) : ℤ) - h - 2 * j ≤ (k : ℤ) - grade he je := by
  unfold grade
  omega

theorem mixedLarge (h j he je : ℕ) (hn : 3 ≤ h + j)
    (hh : he ≤ h) (hj : je ≤ j) :
    mixedCost h j ≤ 2 * (3 - (grade he je : ℤ)) := by
  unfold mixedCost grade
  omega

theorem singleAfter (h j he je : ℕ) (hn : h + j = 1)
    (hh : he ≤ h) (hj : je ≤ j) :
    -(j : ℤ) ≤ 3 - (grade he je : ℤ) := by
  unfold grade
  omega

theorem singleBefore (h j he je : ℕ) (hn : h + j = 1)
    (hh : he ≤ h) (hj : je ≤ j) :
    mixedCost h j ≤ 2 * (4 - (grade he je : ℤ)) := by
  unfold mixedCost grade
  omega

theorem join (h j h' j' : ℕ) (p p' k k' : ℤ)
    (u : p ≤ k - grade h j) (v : p' ≤ k' - grade h' j') :
    p + p' ≤ k + k' - grade (h+h') (j+j') := by
  have := grade_subadd h j h' j'
  omega

theorem threshold (h j : ℕ) :
    4 < grade h j ↔ 9 ≤ 2*h + j := by
  unfold grade
  omega

theorem thresholdAfter (h j : ℕ) :
    3 < grade h j ↔ 7 ≤ 2*h + j := by
  unfold grade
  omega

def careful (h j : ℕ) := grade h j + j % 2

theorem careful_subadd (h j h' j' : ℕ) :
    careful (h + h') (j + j') ≤ careful h j + careful h' j' := by
  unfold careful grade
  omega

theorem careful_terminal (k h j he je : ℕ) (hh : he ≤ h) (hj : je ≤ j) :
    (min k (h+j) : ℤ) - h - 2 * j ≤ (k : ℤ) - careful he je := by
  unfold careful grade
  omega

theorem careful_large (h j he je : ℕ) (hn : 3 ≤ h + j)
    (hh : he ≤ h) (hj : je ≤ j) :
    mixedCost h j ≤ 2 * (3 - (careful he je : ℤ)) := by
  unfold mixedCost careful grade
  omega

theorem careful_single (h j he je : ℕ) (hn : h + j = 1)
    (hh : he ≤ h) (hj : je ≤ j) :
    mixedCost h j ≤ 2 * (4 - (careful he je : ℤ)) ∧
    -(j : ℤ) ≤ 3 - (careful he je : ℤ) := by
  unfold mixedCost careful grade
  omega

/-- Algebra behind elimination of the pure numerical factor.  The three
scalars are even exterior polynomials.  Only the scalar with constant
one has to be inverted. -/
theorem eliminate {R V : Type*} [CommMonoid R] [MulAction R V]
    (s v w : R) (terminal : V) (unit : v * w = 1) :
    s • terminal = (s * v) • (w • terminal) := by
  rw [← mul_smul, mul_assoc, unit, mul_one]

end XuGap.ContactLocal

#print axioms XuGap.ContactLocal.grade
#print axioms XuGap.ContactLocal.grade_subadd
#print axioms XuGap.ContactLocal.grade_mono
#print axioms XuGap.ContactLocal.pureCost
#print axioms XuGap.ContactLocal.mixedCost
#print axioms XuGap.ContactLocal.pureLarge
#print axioms XuGap.ContactLocal.ordinaryPair
#print axioms XuGap.ContactLocal.vacuumPure
#print axioms XuGap.ContactLocal.terminal
#print axioms XuGap.ContactLocal.mixedLarge
#print axioms XuGap.ContactLocal.singleAfter
#print axioms XuGap.ContactLocal.singleBefore
#print axioms XuGap.ContactLocal.join
#print axioms XuGap.ContactLocal.threshold
#print axioms XuGap.ContactLocal.thresholdAfter
#print axioms XuGap.ContactLocal.careful
#print axioms XuGap.ContactLocal.careful_subadd
#print axioms XuGap.ContactLocal.careful_terminal
#print axioms XuGap.ContactLocal.careful_large
#print axioms XuGap.ContactLocal.careful_single
#print axioms XuGap.ContactLocal.eliminate
