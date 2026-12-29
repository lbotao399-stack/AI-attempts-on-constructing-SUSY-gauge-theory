import XuGap.Sprint18CornerThreshold
import XuGap.ActualSU2HaarU01
import XuGap.NativePTransitionCocycle947

/-!
Specialization to the pinned original SU2 and probability Haar, with the
native gamma matrices in their prescribed order (second, then first). A comparison of two
coordinate conventions at the same raw field. No model of the interacting
distribution, no assumption that a repair output detects every input.
-/

namespace XuGap.Sprint18.Native

open MeasureTheory
open XuGap.ActualSU2HaarU01
open XuGap.NativePTransitions947 (gamma1Mat gamma2Mat gamma1Mat_sq gammaMat_anti)
open XuGap.NativePTransitionCocycle947 (central_commutator_zpow)

noncomputable section

theorem generators :
    (∃ a : SU2, mat a = gamma1Mat) ∧ (∃ b : SU2, mat b = gamma2Mat) := by
  constructor
  · apply mat_surjective_special
    rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff']
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [gamma1Mat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, Complex.I_mul_I]
    · simp [gamma1Mat, Matrix.det_fin_two, Complex.I_mul_I]
  · apply mat_surjective_special
    rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff']
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [gamma2Mat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
    · simp [gamma2Mat, Matrix.det_fin_two]

def a : SU2 := generators.1.choose
def b : SU2 := generators.2.choose
def minus : SU2 := a*a

theorem mat_mul (u v : SU2) : mat (u*v) = mat u * mat v := rfl

theorem mat_a : mat a = gamma1Mat := generators.1.choose_spec
theorem mat_b : mat b = gamma2Mat := generators.2.choose_spec
theorem mat_minus : mat minus = -1 := by
  rw [minus, mat_mul, mat_a, gamma1Mat_sq]

theorem central (u : SU2) : Commute minus u := by
  apply mat_injective
  rw [mat_mul, mat_mul, mat_minus, neg_mul, mul_neg, one_mul, mul_one]

theorem anticommuting : a*b = minus*(b*a) := by
  apply mat_injective
  rw [mat_mul, mat_mul, mat_mul, mat_a, mat_b, mat_minus, neg_mul, one_mul, gammaMat_anti]

def frame (k : Sheet) := b ^ (k 1) * a ^ (k 0)

theorem frame_mul (k l : Sheet) :
    frame k * frame l = minus ^ (k 0 * l 1) * frame (k+l) := by
  have h := central_commutator_zpow a b minus central anticommuting (k 0) (l 1)
  have hc := ((central (b ^ (k 1))).zpow_left (k 0 * l 1)).eq
  simp only [frame, Pi.add_apply, zpow_add]
  rw [← mul_assoc, mul_assoc (b ^ (k 1)), h, ← mul_assoc, ← hc]
  group

def native : Deck SU2 := ⟨frame, minus, central, frame_mul⟩

theorem right_haar : Measure.IsMulRightInvariant haar := by
  constructor
  intro g
  let ν := haar.map (· * g)
  letI : IsProbabilityMeasure ν := isProbabilityMeasure_map (measurable_mul_const g).aemeasurable
  letI : Measure.IsMulLeftInvariant ν := by
    constructor
    intro u
    unfold ν
    rw [Measure.map_map (measurable_const_mul _) (measurable_mul_const _)]
    have he : (u * ·) ∘ (· * g) = (· * g) ∘ (u * ·) := by
      funext t
      exact (mul_assoc u t g).symm
    rw [he, ← Measure.map_map (measurable_mul_const _) (measurable_const_mul _),
      map_mul_left_eq_self]
  exact haar_unique ν

def tr (u : SU2) : ℝ := (Matrix.trace (mat u)).re

theorem tr_conj (g u : SU2) : tr (g*u*g⁻¹) = tr u := by
  unfold tr
  rw [mat_mul, Matrix.trace_mul_comm, ← mat_mul, inv_mul_cancel_left]

theorem tr_flip (u : SU2) : tr (minus*u) = -tr u := by
  simp [tr, mat_mul, mat_minus]

variable {V : Type*} {E : V → V → Type*} {x y z v : V} (s : V → Sheet) (U : Field E SU2)

/-- Even after an arbitrary shared frame change, an uncorrected corner
reverses the fundamental trace. -/
theorem corner_trace (w : Walk E x x) (hq : disp (crossing s) w = 1) (g : V → SU2) :
    tr (word (gauge g (seam native s U)) w) = -tr (word (cover native s U) w) := by
  have h := seam_word native s U w
  rw [hq, zpow_one, word_gauge] at h
  simp only [Function.comp_apply] at h
  rw [word_gauge, tr_conj, ← tr_conj (native.γ (s x)), h]
  exact tr_flip _

variable [Fintype V] [Countable (Key E)]

/-- The exact simultaneous conjugacy test for the original gauge group. -/
theorem actual_law_iff {r : V} (T : Routes E r) (A P : Field E SU2) :
    framedLaw haar P = framedLaw haar A ↔
      ∃ k : SU2, ∀ ⦃i j⦄ (e : E i j), based T P e = k * based T A e * k⁻¹ := by
  letI := right_haar
  exact law_iff haar A P T

/-- For every nontraceless corner, uncorrected and genuine inputs have
disjoint full Haar orbits. Correct coordinates give the same law exactly. -/
theorem corner_comparison (p : E x y) (q : E y z) (t : E x v) (u : E v z)
    (hp : s y 0 = s x 0 + 1) (hp' : s y 1 = s x 1)
    (hq : s z 1 = s y 1 + 1) (ht : s v 1 = s x 1 + 1)
    (htr : tr (word (cover native s U) (square p q t u)) ≠ 0) :
    framedLaw haar (cover native s U) = framedLaw haar (corrected native s U) ∧
    framedLaw haar (cover native s U) (Set.range (seen (cover native s U))) = 1 ∧
    framedLaw haar (seam native s U) (Set.range (seen (cover native s U))) = 0 := by
  letI := right_haar
  refine ⟨cover_law haar native s U, separated_laws haar _ _ ?_⟩
  rintro ⟨h, he⟩
  have hc := corner_trace s U _ (square_charge s p q t u hp hp' hq ht) (fun _ => 1)
  rw [word_gauge, tr_conj, he, word_gauge, tr_conj] at hc
  exact htr (by linarith)

omit [Fintype V] [Countable (Key E)] in
/-- On the all-identity array the corner word has exactly zero curvature
on the cover. Its raw representative trace is -2 in every site frame. -/
theorem flat_corner (p : E x y) (q : E y z) (t : E x v) (u : E v z)
    (hp : s y 0 = s x 0 + 1) (hp' : s y 1 = s x 1)
    (hq : s z 1 = s y 1 + 1) (ht : s v 1 = s x 1 + 1)
    (g : V → SU2) :
    let I : Field E SU2 := fun ⦃_ _⦄ _ => 1
    word (cover native s I) (square p q t u) = 1 ∧
    tr (word (gauge g (seam native s I)) (square p q t u)) = -2 := by
  let I : Field E SU2 := fun ⦃_ _⦄ _ => 1
  have h : word (cover native s I) (square p q t u) = 1 := by
    simp [square, word, I, cover]
  have ht1 : tr 1 = 2 := by
    change (Matrix.trace (1 : Mat2)).re = 2
    norm_num [Matrix.trace, Fin.sum_univ_two]
  refine ⟨h, ?_⟩
  have he := corner_trace s I _ (square_charge s p q t u hp hp' hq ht) g
  rw [h, ht1] at he
  exact he

end
end XuGap.Sprint18.Native

#print axioms XuGap.Sprint18.Native.generators
#print axioms XuGap.Sprint18.Native.mat_mul
#print axioms XuGap.Sprint18.Native.mat_a
#print axioms XuGap.Sprint18.Native.mat_b
#print axioms XuGap.Sprint18.Native.mat_minus
#print axioms XuGap.Sprint18.Native.central
#print axioms XuGap.Sprint18.Native.anticommuting
#print axioms XuGap.Sprint18.Native.frame_mul
#print axioms XuGap.Sprint18.Native.right_haar
#print axioms XuGap.Sprint18.Native.tr_conj
#print axioms XuGap.Sprint18.Native.tr_flip
#print axioms XuGap.Sprint18.Native.corner_trace
#print axioms XuGap.Sprint18.Native.corner_comparison
#print axioms XuGap.Sprint18.Native.actual_law_iff
#print axioms XuGap.Sprint18.Native.flat_corner
