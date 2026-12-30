import Paper.Target

namespace Paper.TargetNonWickAux
open Matrix
open scoped InnerProductSpace SchwartzMap
noncomputable section

variable (T : QuantumTheory)
abbrev E := T.domain →ₗ[ℂ] T.domain

/-- Vacuum two-field coefficient of actual linear endomorphisms on the target domain. -/
def pair (Ω : T.domain) (A B : E T) : ℂ :=
  ⟪(Ω:T.H), (A (B Ω):T.H)⟫_ℂ

/-- The ordered four-field Wick discrepancy as in the exact target. -/
def residual (Ω : T.domain) (A B C D : E T) : ℂ :=
  ⟪(Ω:T.H), (A (B (C (D Ω))):T.H)⟫_ℂ
    - pair T Ω A B * pair T Ω C D
    + pair T Ω A C * pair T Ω B D
    - pair T Ω A D * pair T Ω B C

variable {T} (Ω : T.domain)

lemma residual_add1 (A A' B C D : E T) :
    residual T Ω (A + A') B C D = residual T Ω A B C D + residual T Ω A' B C D := by
  simp [residual, pair, add_mul]
  ring

lemma residual_smul1 (c : ℂ) (A B C D : E T) :
    residual T Ω (c • A) B C D = c * residual T Ω A B C D := by
  simp [residual, pair]
  ring

lemma residual_add2 (A B B' C D : E T) :
    residual T Ω A (B + B') C D = residual T Ω A B C D + residual T Ω A B' C D := by
  simp [residual, pair, map_add, add_mul, mul_add]
  ring

lemma residual_smul2 (c : ℂ) (A B C D : E T) :
    residual T Ω A (c • B) C D = c * residual T Ω A B C D := by
  simp [residual, pair, map_smul]
  ring

lemma residual_add3 (A B C C' D : E T) :
    residual T Ω A B (C + C') D = residual T Ω A B C D + residual T Ω A B C' D := by
  simp [residual, pair, map_add, add_mul, mul_add]
  ring

lemma residual_smul3 (c : ℂ) (A B C D : E T) :
    residual T Ω A B (c • C) D = c * residual T Ω A B C D := by
  simp [residual, pair, map_smul]
  ring

lemma residual_add4 (A B C D D' : E T) :
    residual T Ω A B C (D + D') = residual T Ω A B C D + residual T Ω A B C D' := by
  simp [residual, pair, map_add, add_mul, mul_add]
  ring

lemma residual_smul4 (c : ℂ) (A B C D : E T) :
    residual T Ω A B C (c • D) = c * residual T Ω A B C D := by
  simp [residual, pair, map_smul]
  ring


lemma residual_sum1 {ι : Type*} (s : Finset ι) (a : ι → E T) (B C D : E T) :
    residual T Ω (∑ i ∈ s, a i) B C D = ∑ i ∈ s, residual T Ω (a i) B C D := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [residual, pair]
  | insert i s hi ih => simp [Finset.sum_insert hi, residual_add1, ih]

lemma residual_sum2 {ι : Type*} (s : Finset ι) (a : ι → E T) (A C D : E T) :
    residual T Ω A (∑ i ∈ s, a i) C D = ∑ i ∈ s, residual T Ω A (a i) C D := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [residual, pair]
  | insert i s hi ih => simp [Finset.sum_insert hi, residual_add2, ih]

lemma residual_sum3 {ι : Type*} (s : Finset ι) (a : ι → E T) (A B D : E T) :
    residual T Ω A B (∑ i ∈ s, a i) D = ∑ i ∈ s, residual T Ω A B (a i) D := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [residual, pair]
  | insert i s hi ih => simp [Finset.sum_insert hi, residual_add3, ih]

lemma residual_sum4 {ι : Type*} (s : Finset ι) (a : ι → E T) (A B C : E T) :
    residual T Ω A B C (∑ i ∈ s, a i) = ∑ i ∈ s, residual T Ω A B C (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [residual, pair]
  | insert i s hi ih => simp [Finset.sum_insert hi, residual_add4, ih]

/-- Non-Wick of finite combinations of the actual target fermionic fields implies a witness
    in the original physical field components. The hypothesis is supplied by the physical
    sector short-distance argument, not inferred from a generic free model. -/
theorem exists_component_nonWick (s : Finset Field)
    (hs : ∀ l ∈ s, l.fermionic) (c0 c1 c2 c3 : Field → ℂ)
    (f0 f1 f2 f3 : 𝓢(Space,ℂ))
    (hn : residual T Ω
      (∑ l ∈ s, c0 l • T.field l f0) (∑ l ∈ s, c1 l • T.field l f1)
      (∑ l ∈ s, c2 l • T.field l f2) (∑ l ∈ s, c3 l • T.field l f3) ≠ 0) :
    ∃ (l : Fin 4 → Field) (f : Fin 4 → 𝓢(Space,ℂ)), (∀ j, (l j).fermionic) ∧
      let v := fun w : List (Fin 4) => ⟪(Ω:T.H), T.word (w.map fun j => (l j,f j)) Ω⟫_ℂ
      v [0,1,2,3] ≠ v [0,1] * v [2,3] - v [0,2] * v [1,3] + v [0,3] * v [1,2] := by
  classical
  have h : ∃ l0 ∈ s, ∃ l1 ∈ s, ∃ l2 ∈ s, ∃ l3 ∈ s,
      residual T Ω (T.field l0 f0) (T.field l1 f1) (T.field l2 f2) (T.field l3 f3) ≠ 0 := by
    by_contra! hno
    apply hn
    simp_rw [residual_sum1, residual_smul1, residual_sum2, residual_smul2,
      residual_sum3, residual_smul3, residual_sum4, residual_smul4]
    apply Finset.sum_eq_zero
    intro l0 hl0
    rw [mul_eq_zero]
    right
    apply Finset.sum_eq_zero
    intro l1 hl1
    rw [mul_eq_zero]
    right
    apply Finset.sum_eq_zero
    intro l2 hl2
    rw [mul_eq_zero]
    right
    apply Finset.sum_eq_zero
    intro l3 hl3
    simp [hno l0 hl0 l1 hl1 l2 hl2 l3 hl3]
  obtain ⟨l0, hl0, l1, hl1, l2, hl2, l3, hl3, hh⟩ := h
  refine ⟨![l0,l1,l2,l3], ![f0,f1,f2,f3], ?_, ?_⟩
  · intro j
    fin_cases j <;> simp [hs l0 hl0, hs l1 hl1, hs l2 hl2, hs l3 hl3]
  · intro v heq
    apply hh
    simp [residual, pair]
    simp [v, QuantumTheory.word] at heq
    rw [heq]
    ring

/-- The actual three-color mismatch coefficient at four equally spaced points. -/
theorem freePairMismatch :
    3 * (((1 : ℚ) / 256 + 1 / 81) - (1 + 1 / 81) / 64 + (1 + 1 / 256) / 27) = 65 / 576 := by
  norm_num

#print axioms exists_component_nonWick
#print axioms freePairMismatch

end
end Paper.TargetNonWickAux
