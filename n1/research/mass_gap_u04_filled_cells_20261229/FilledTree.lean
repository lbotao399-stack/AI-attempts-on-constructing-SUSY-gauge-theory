import XuGap.FilledSheet

/-!
# A positive calculation with adaptive choices of roots

Read a derivation from its conclusion to its leaves. At a hit
the next calculation, including its chosen roots, can depend on
the full entry just seen. At a split, distribute a nonnegative
budget among the different templates. A branch may terminate
with smaller or zero cost, for instance on a repeated label.
-/

noncomputable section
namespace XuGap.Filled

variable {Λ : Type}

/-- The indices are the number of remaining marked hits, the
unmarked allowance, and the cost, in this order. E is empty
for linear propagation of a mixed set. -/
inductive Funded (D : Sheet Λ) (r : ℝ) (E : D.root → Set D.index) : ℕ → ℝ → ℝ → Prop
  | leaf {c x : ℝ} (h : x ≤ c) : Funded D r E 0 c x
  | shrink {k : ℕ} {c x y : ℝ} (h : Funded D r E k c y) (hy : x ≤ y) : Funded D r E k c x
  | split {J : Type} {k : ℕ} (s : Finset J) (a b : J → ℝ) {c : ℝ}
      (cap : ∑ i ∈ s, a i ≤ c)
      (sub : ∀ i ∈ s, Funded D r E k (a i) (b i)) :
      Funded D r E k c (∑ i ∈ s, b i)
  | hit {k : ℕ} {c : ℝ} (hc : 0 ≤ c) (z u : D.root) (s t : Finset D.index)
      (hs : (↑s : Set D.index) ⊆ E z) (ht : (↑t : Set D.index) ⊆ D.crossSet u)
      (a b : D.index → ℝ)
      (left : ∀ i ∈ s, Funded D r E k c (a i))
      (right : ∀ i ∈ t, Funded D r E k c (b i)) :
      Funded D r E (k+1) c
        ((∑ i ∈ s, price r 2 (D.x i) * a i) + ∑ i ∈ t, price r 2 (D.x i) * b i)

variable {D : Sheet Λ} {E : D.root → Set D.index} {r g q : ℝ}

theorem hit_sum (s : Finset D.index) (a : D.index → ℝ) {A b : ℝ}
    (hr : 0 ≤ r) (hA : 0 ≤ A) (hc : ∑ i ∈ s, price r 2 (D.x i) ≤ b)
    (h : ∀ i ∈ s, a i ≤ A) :
    ∑ i ∈ s, price r 2 (D.x i) * a i ≤ b * A := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hc hA)
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (h i hi)
    (price_nonneg hr _ _)

theorem Funded.sum {k : ℕ} {c x : ℝ} (h : Funded D r E k c x)
    (hr : 0 ≤ r) (hg : 0 ≤ g) (hq : 0 ≤ q)
    (hl : D.bound E r g) (hm : D.bound D.crossSet r q) :
    x ≤ c * (g+q)^k := by
  induction h with
  | leaf h => simpa using h
  | shrink _ h ih => exact h.trans ih
  | @split J j s a b c cap _ ih =>
    refine (Finset.sum_le_sum ih).trans ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right cap (pow_nonneg (add_nonneg hg hq) _)
  | @hit j c hc z u s t hs ht a b _ _ ih₁ ih₂ =>
    have hA := mul_nonneg hc (pow_nonneg (add_nonneg hg hq) j)
    refine (add_le_add (hit_sum s a hr hA (hl z s hs) ih₁)
      (hit_sum t b hr hA (hm u t ht) ih₂)).trans_eq ?_
    rw [pow_succ]
    ring

#print axioms XuGap.Filled.Funded
#print axioms XuGap.Filled.hit_sum
#print axioms XuGap.Filled.Funded.sum

end XuGap.Filled
