import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

noncomputable section
namespace Overlap.SingleMark

variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E]

theorem join_exponent (i j k b : ℤ) :
    j - i + (k - j - b) = k - (i + b) := by ring

theorem join_operator (z : K) (hz : z ≠ 0) (i j k : ℤ) (f : E →ₗ[K] E) (x : E) :
    z ^ (k - j) • f (z ^ (j - i) • x) = z ^ (k - i) • f x := by
  rw [map_smul, smul_smul, ← zpow_add₀ hz]
  congr 2
  ring

/-- Strictly negative exponents in a finite Laurent calculation. -/
def negative (x : ℤ → E) (m : ℤ) : E := if m < 0 then x m else 0

/-- Strictly positive exponents in a finite Laurent calculation. -/
def positive (x : ℤ → E) (m : ℤ) : E := if 0 < m then x m else 0

def change (q : K) (L G : ℤ → E) (m : ℤ) : E :=
  q⁻¹ • positive L m - negative G m

theorem ends (x : ℤ → E) (hx : x 0 = 0) (m : ℤ) :
    negative x m + positive x m = x m := by
  rcases lt_trichotomy m 0 with h|h|h
  · simp [negative, positive, h, not_lt.mpr h.le]
  · subst m
    simp [negative, positive, hx]
  · simp [negative, positive, h, not_lt.mpr h.le]

theorem allocation (q : K) (hq : q ≠ 0) (L G R : ℤ → E)
    (hl : L 0 = 0) (hg : G 0 = 0) (hr : ∀ m, -L m - q • G m = R m) (m : ℤ) :
    L m - q • change q L G m = -negative R m ∧
    G m + change q L G m = -(q⁻¹ • positive R m) := by
  unfold change
  rcases lt_trichotomy m 0 with h|h|h
  · simp only [negative, positive, if_pos h, if_neg (not_lt.mpr h.le), ← hr m,
      smul_zero, zero_sub, smul_neg]
    constructor <;> abel
  · subst m
    simp [positive, negative, hl, hg]
  · simp only [negative, positive, if_pos h, if_neg (not_lt.mpr h.le), ← hr m,
      sub_zero, smul_inv_smul₀ hq, inv_smul_smul₀ hq, smul_sub, smul_neg]
    constructor <;> abel

theorem unique_ends (q : K) (hq : q ≠ 0) (L G L' G' : ℤ → E)
    (hl : ∀ m, 0 ≤ m → L m = 0) (hg : ∀ m, m ≤ 0 → G m = 0)
    (hl' : ∀ m, 0 ≤ m → L' m = 0) (hg' : ∀ m, m ≤ 0 → G' m = 0)
    (hs : ∀ m, L m + q • G m = L' m + q • G' m) :
    L = L' ∧ G = G' := by
  have both : ∀ m, L m = L' m ∧ G m = G' m := by
    intro m
    have h := hs m
    rcases le_total m 0 with hm | hm
    · rw [hg m hm, hg' m hm] at h
      exact ⟨add_right_cancel h, (hg m hm).trans (hg' m hm).symm⟩
    · rw [hl m hm, hl' m hm] at h
      have a := congrArg (fun x : E => q⁻¹ • x) (add_left_cancel h)
      exact ⟨(hl m hm).trans (hl' m hm).symm, by simpa only [inv_smul_smul₀ hq] using a⟩
  exact ⟨funext fun m => (both m).1, funext fun m => (both m).2⟩

theorem six_parts (q : K) (e : Fin 6 → K) (he : ∑ i, e i = q-1)
    (b : Fin 6 → E) (L G Δ : E) :
    -(L - q • Δ) - q • (G + Δ) = -L - q • G ∧
    (∑ i, (b i - e i • Δ)) - ((L - q • Δ) + (G + Δ)) =
        (∑ i, b i) - (L + G) := by
  rw [Finset.sum_sub_distrib, ← Finset.sum_smul, he, sub_smul, one_smul, smul_add]
  constructor <;> abel

#print axioms Overlap.SingleMark.join_exponent
#print axioms Overlap.SingleMark.join_operator
#print axioms Overlap.SingleMark.negative
#print axioms Overlap.SingleMark.positive
#print axioms Overlap.SingleMark.change
#print axioms Overlap.SingleMark.ends
#print axioms Overlap.SingleMark.allocation
#print axioms Overlap.SingleMark.unique_ends
#print axioms Overlap.SingleMark.six_parts

end Overlap.SingleMark
