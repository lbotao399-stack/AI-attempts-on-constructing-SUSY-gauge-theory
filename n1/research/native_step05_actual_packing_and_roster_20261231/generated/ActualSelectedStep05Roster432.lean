import Step05FiniteApprox
import TargetReflection
import CompactTensor

/-! Concrete selected half-word roster for the finite Step05 conclusion.
The canonical reflected physical word is NEGATIVE-first, but literal
Paper.TimeOrdered is decreasing Euclidean time. Use positive-first
followed by reversed-reflected negative, with the explicit Koszul
crossing sign. The actual field reflection matching is a distinct
physical source (raw one-face finite covariance not assumed). -/
open scoped SchwartzMap Topology BigOperators
namespace Step18.Canonical
open Complex Matrix Filter
noncomputable section

/-- Actual fixed-period two-half support, with a positive physical
margin at both planes and literal target internal time ordering. -/
structure SelectedHalfWord (u d margin : ℝ) where
  word : Word
  ordered : Paper.TimeOrdered word.test
  buffer : ∀ x ∈ tsupport word.test, ∀ j,
    u+margin ≤ x j 3 ∧ x j 3 ≤ u+d/2-margin

theorem SelectedHalfWord.positive {u d margin : ℝ}
    (w : SelectedHalfWord u d margin) (hm : 0<margin) :
    w.word.Positive 3 u := by
  intro x hx j
  exact lt_of_lt_of_le (by linarith : u<u+margin) (w.buffer x hx j).1

theorem reflectedTest_ordered (w : Word) (u : ℝ)
    (hw : Paper.TimeOrdered w.test) :
    Paper.TimeOrdered (reflectedTest 3 u w.test) := by
  refine ⟨reflectedTest_hasCompactSupport 3 u _ hw.1,?_⟩
  intro x hx i j hij
  have he : (reflectedTest 3 u w.test : Configuration w.length → ℂ) =
      star ∘ (w.test ∘ reverseReflect 3 u) := by
    funext y
    exact reflectedTest_apply 3 u w.test y
  rw [he, tsupport_comp_eq (by simp)] at hx
  have hh := tsupport_comp_subset_preimage w.test
    (reverseReflect_continuous w.length 3 u) hx
  have ho := hw.2 hh j.rev i.rev (Fin.rev_lt_rev.mpr hij)
  simp [reverseReflect,reflectPoint] at ho
  linarith

/-- Positive first, reflected negative second. Both internal lists stay
decreasing after the time reflection reverses the negative list. -/
def orderedReflectedProfile {u d margin : ℝ}
    (w v : SelectedHalfWord u d margin) : JointTest (v.word.length+w.word.length) :=
  compactTensor v.word.test (reflectedTest 3 u w.word.test) v.ordered.1
    (reflectedTest_hasCompactSupport 3 u _ w.ordered.1)

theorem orderedReflectedProfile_ordered {u d margin : ℝ}
    (w v : SelectedHalfWord u d margin) (hm : 0<margin) :
    Paper.TimeOrdered (orderedReflectedProfile w v) := by
  refine ⟨compactTensor_hasCompactSupport _ _ _ _,?_⟩
  intro x hx
  have he : (orderedReflectedProfile w v : Configuration
      (v.word.length+w.word.length) → ℂ) =
      (fun x => v.word.test (fun j => x (Fin.castAdd w.word.length j))) *
      (fun x => reflectedTest 3 u w.word.test (fun j => x (Fin.natAdd v.word.length j))) := by
    funext y
    rfl
  rw [he] at hx
  have hp := tsupport_comp_subset_preimage v.word.test
    (show Continuous (fun x : Configuration (v.word.length+w.word.length) =>
      fun j : Fin v.word.length => x (Fin.castAdd w.word.length j)) by fun_prop)
      (tsupport_mul_subset_left hx)
  have hn := tsupport_comp_subset_preimage (reflectedTest 3 u w.word.test)
    (show Continuous (fun x : Configuration (v.word.length+w.word.length) =>
      fun j : Fin w.word.length => x (Fin.natAdd v.word.length j)) by fun_prop)
      (tsupport_mul_subset_right hx)
  intro i j
  refine Fin.addCases ?_ ?_ i
  · intro i'
    refine Fin.addCases ?_ ?_ j
    · intro j' h
      exact v.ordered.2 hp i' j' (by exact h)
    · intro j' _
      exact lt_trans (reflectedTest_negative w.word 3 u (w.positive hm) _ hn j')
        (v.positive hm _ hp i')
  · intro i'
    refine Fin.addCases ?_ ?_ j
    · intro j' h
      have q : v.word.length+i'.val < j'.val := h
      omega
    · intro j' h
      have q : v.word.length+i'.val < v.word.length+j'.val := h
      exact (reflectedTest_ordered w.word u w.ordered).2 hn i' j' (by omega)

/-- The exact target reflection matrix, not a freely supplied label
reflection, and the actual field parity crossing of the two ordered
lists. For nonzero reflection coefficients field grades are preserved. -/
def actualSelectedReflectedTerm {u d margin : ℝ}
    (w v : SelectedHalfWord u d margin) (hm : 0<margin)
    (l : Fin w.word.length → Paper.Field) : Paper.LiteralGramTerm where
  k := v.word.length+w.word.length
  labels := Fin.append v.word.labels l
  profile := orderedReflectedProfile w v
  coefficient := crossingSign (List.ofFn w.word.labels) (List.ofFn v.word.labels) *
    reflectionCoeff targetLabelReflection 3 w.word l
  ordered := orderedReflectedProfile_ordered w v hm

/-- Full finite label expansion. No choice of arbitrary target terms,
no diagonal-only restriction on the word family. -/
def actualSelectedReflectedTerms {u d margin : ℝ}
    (w v : SelectedHalfWord u d margin) (hm : 0<margin) : List Paper.LiteralGramTerm :=
  (Finset.univ : Finset (Fin w.word.length → Paper.Field)).toList.map
    (actualSelectedReflectedTerm w v hm)

/-- Native finite Step05 consumer on the concrete selected physical
reflected roster. The actual errors/auxiliary PSD remain the source
inputs, not additional cutoff convergence. -/
theorem actual_selected_step05_finite_error {m : ℕ}
    {u d margin : ℝ} (hm : 0<margin)
    (words : Fin m → SelectedHalfWord u d margin)
    (N : ℕ → ℕ+) (a β : ℕ → ℝ) (c : Paper.SU2 → ℝ)
    (Z : ℕ → Matrix Paper.Field Paper.Field ℂ)
    (A : ℕ → ℕ → Matrix (Fin m) (Fin m) ℂ)
    (r : ℕ → ℝ) (ε : ℕ → Fin m → Fin m → ℕ → ℝ)
    (small : Filter.Tendsto r Filter.atTop (𝓝 0))
    (he : ∀ t i j, Filter.Tendsto (ε t i j) Filter.atTop (𝓝 0))
    (err : ∀ t i j, ∀ᶠ n in Filter.atTop,
      ‖Paper.literalGramRead (N n) (a n) (β n) c (Z n)
        (actualSelectedReflectedTerms (words i) (words j) hm) - A t n i j‖ ≤
        r t + ε t i j n)
    (aux : ∀ t n, Paper.ReflectedGramPositive (A t n))
    (v : Fin m → ℂ) :
    ∃ δ : ℕ → ℝ, Filter.Tendsto δ Filter.atTop (𝓝 0) ∧ ∀ n,
      0≤δ n ∧ -δ n ≤ (Paper.reflectedGramEval
        (fun i j => Paper.literalGramRead (N n) (a n) (β n) c (Z n)
          (actualSelectedReflectedTerms (words i) (words j) hm)) v).re :=
  Paper.actual_literal_step05_finite_error N a β c Z
    (fun i j => actualSelectedReflectedTerms (words i) (words j) hm)
    A r ε small he err aux v

#print axioms reflectedTest_ordered
#print axioms orderedReflectedProfile_ordered
#print axioms actual_selected_step05_finite_error
end
end Step18.Canonical
