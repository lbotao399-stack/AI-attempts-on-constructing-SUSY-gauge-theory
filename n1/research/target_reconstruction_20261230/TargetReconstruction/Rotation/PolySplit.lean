import TargetReconstruction.Rotation.Rate

/-! # Reduction on a meridian of the quadric -/

namespace TargetReconstruction.Rotation.Poly
open MeasureTheory Complex Filter Paper
open scoped Topology InnerProductSpace ComplexConjugate
noncomputable section

open MvPolynomial

abbrev MP := MvPolynomial (Fin 4) ℂ
abbrev Dir := EuclideanSpace ℝ (Fin 3)

def pt (u t : ℂ) (e : Dir) : Fin 4 → ℂ := Fin.snoc (fun i => u * e i) t

@[simp] lemma pt_sp (u t : ℂ) (e : Dir) (i : Fin 3) :
    pt u t e i.castSucc = u * e i := Fin.snoc_castSucc _ _ _

@[simp] lemma pt_tm (u t : ℂ) (e : Dir) : pt u t e (Fin.last 3) = t := Fin.snoc_last _ _

lemma tube_eq (η : ℝ) (e : Dir) : tubePoint η e = pt (I * Real.sinh η) (Real.cosh η) e := by
  simp [tubePoint, pt, mul_assoc]

lemma norm_sum {n : ℕ} (e : EuclideanSpace ℝ (Fin n)) :
    ∑ i, (e i)^2 = ‖e‖^2 := by simp [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs]

lemma degree_ind {motive : ℕ → MP → Prop}
    (const : ∀ d a, motive d (C a))
    (add : ∀ d p q, motive d p → motive d q → motive d (p + q))
    (mul : ∀ d p i, motive d p → motive (d+1) (p * X i))
    {d : ℕ} {p : MP} (hp : p.totalDegree ≤ d) : motive d p := by
  classical
  induction p using MvPolynomial.induction_on'' generalizing d with
  | C a => exact const d a
  | monomial_add a b f ha hb hf hm =>
    have ha' : coeff a f = 0 := by rw [Finsupp.notMem_support_iff] at ha; exact ha
    apply add
    · apply hm
      refine le_trans (totalDegree_le_of_support_subset ?_) hp
      simp [support_monomial, hb, mem_support_iff, ha']
    · apply hf
      refine le_trans (totalDegree_le_of_support_subset ?_) hp
      intro m h
      have hne : a ≠ m := by rintro rfl; exact (mem_support_iff.mp h) ha'
      simpa [mem_support_iff, coeff_monomial, hne, Ne.symm hne] using (mem_support_iff.mp h)
  | mul_X p i ih =>
    by_cases hz : p = 0
    · simpa [hz] using const d 0
    rw [totalDegree_mul_of_isDomain hz (X_ne_zero _), totalDegree_X] at hp
    cases d with
    | zero => omega
    | succ d => exact mul d p i (ih (by omega))

private def Low (d : ℕ) (p : MP) := p = 0 ∨ p.totalDegree < d

private lemma low_add {d : ℕ} {p q : MP} (hp : Low d p) (hq : Low d q) : Low d (p+q) := by
  rcases hp with rfl|hp
  · simpa using hq
  rcases hq with rfl|hq
  · exact Or.inr (by simpa)
  exact Or.inr ((totalDegree_add _ _).trans_lt (max_lt hp hq))

private lemma low_mul {d : ℕ} {p : MP} (hp : Low d p) (i : Fin 4) : Low (d+1) (p * X i) := by
  rcases hp with rfl|hp
  · exact Or.inl (zero_mul _)
  exact Or.inr ((totalDegree_mul _ _).trans_lt (by rw [totalDegree_X]; omega))

private def Sq : MP := ∑ i : Fin 3, X i.castSucc ^ 2

private lemma eval_sq {e : Dir} (he : ‖e‖ = 1) (u t : ℂ) :
    eval (pt u t e) Sq = u ^ 2 := by
  simp only [Sq, map_sum, map_pow, eval_X, pt_sp, mul_pow, ← Finset.mul_sum]
  have h : ∑ i, (e i : ℂ)^2 = 1 := by exact_mod_cast (show ∑ i, (e i)^2 = 1 by rw [norm_sum, he, one_pow])
  rw [h, mul_one]

private def Reduced (d : ℕ) (p : MP) : Prop :=
    ∃ L A B : MP, Low d L ∧ A.totalDegree ≤ d ∧ Low d B ∧
    ∀ (e : Dir), ‖e‖ = 1 → ∀ u t : ℂ, u^2+t^2 = 1 →
      eval (pt u t e) p = eval (pt u t e) L + eval (pt u t e) A + t * eval (pt u t e) B ∧
      eval (pt u t e) A = u^d * eval (pt 1 0 e) A ∧
      eval (pt u t e) B = u^(d-1) * eval (pt 1 0 e) B

private lemma full_split {d : ℕ} {p : MP} (hp : p.totalDegree ≤ d) : Reduced d p := by
  refine degree_ind (motive := Reduced) ?_ ?_ ?_ hp
  · intro d a
    cases d with
    | zero => exact ⟨0, C a, 0, Or.inl rfl, by simp, Or.inl rfl, by simp⟩
    | succ d => exact ⟨C a, 0, 0, Or.inr (by simp), by simp, Or.inl rfl, by simp⟩
  · intro d p q hp hq
    obtain ⟨L,A,B,hL,hA,hB,h⟩ := hp
    obtain ⟨M,F,G,hM,hF,hG,k⟩ := hq
    refine ⟨L+M,A+F,B+G,low_add hL hM,(totalDegree_add _ _).trans (max_le hA hF),
      low_add hB hG, fun e he u t hut => ?_⟩
    obtain ⟨h1,h2,h3⟩ := h e he u t hut
    obtain ⟨k1,k2,k3⟩ := k e he u t hut
    simp only [map_add,h1,k1,h2,k2,h3,k3]
    constructor
    · ring
    constructor <;> ring
  · intro d p i ih
    obtain ⟨L,A,B,hL,hA,hB,h⟩ := ih
    have step (u : ℂ) (z : Fin 4 → ℂ) :
        u * (u^(d-1) * eval z B) = u^d * eval z B := by
      cases d with
      | zero =>
        have : B = 0 := hB.resolve_right (by omega)
        simp [this]
      | succ d => simp only [Nat.add_sub_cancel, pow_succ]; ring
    cases i using Fin.lastCases with
    | cast i =>
      refine ⟨L * X i.castSucc, A * X i.castSucc, B * X i.castSucc, low_mul hL _,
        (totalDegree_mul _ _).trans (by rw [totalDegree_X]; omega), low_mul hB _,
        fun e he u t hut => ?_⟩
      obtain ⟨h1,h2,h3⟩ := h e he u t hut
      simp only [map_mul, eval_X, pt_sp, h1, h2, h3, Nat.add_sub_cancel, pow_succ]
      refine ⟨by ring, by ring, ?_⟩
      linear_combination (e i : ℂ) * step u (pt 1 0 e)
    | last =>
      have hb : B.totalDegree ≤ d := by rcases hB with rfl|hB; simp; omega
      have hs : Sq.totalDegree ≤ 2 := by
        unfold Sq
        rw [Fin.sum_univ_three]
        exact (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans (by simp)) (by simp))
      have hs' : (-Sq * B).totalDegree ≤ d+1 := by
        rcases hB with rfl|hB
        · simp
        apply (totalDegree_mul _ _).trans
        rw [totalDegree_neg]
        omega
      refine ⟨L * X (Fin.last 3) + B, -Sq * B, A, low_add (low_mul hL _) (Or.inr (by omega)),
        hs', Or.inr (by omega), fun e he u t hut => ?_⟩
      obtain ⟨h1,h2,h3⟩ := h e he u t hut
      simp only [map_mul, map_add, map_neg, eval_X, pt_tm, eval_sq he, Nat.add_sub_cancel]
      refine ⟨?_, ?_, h2⟩
      · rw [h1]
        linear_combination eval (pt u t e) B * hut
      · rw [h3, pow_succ]
        linear_combination -u * step u (pt 1 0 e)

lemma split {d : ℕ} {p : MP} (hp : p.totalDegree ≤ d+1) :
    ∃ L : MP, L.totalDegree ≤ d ∧ ∀ e : Dir, ‖e‖ = 1 →
    ∃ a b : ℂ, ∀ u t : ℂ, u^2+t^2 = 1 →
      eval (pt u t e) p = eval (pt u t e) L + u^(d+1)*a + t*u^d*b := by
  obtain ⟨L,A,B,hL,_,_,h⟩ := full_split hp
  refine ⟨L, by rcases hL with rfl|hL; simp; omega, fun e he =>
    ⟨eval (pt 1 0 e) A, eval (pt 1 0 e) B, fun u t hut => ?_⟩⟩
  obtain ⟨h1,h2,h3⟩ := h e he u t hut
  rw [h1, h2, h3, Nat.add_sub_cancel, mul_assoc t]

