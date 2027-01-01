import WindowJets.Inverse

/-! Relocate the rate before summing an intermediate index. The same nonnegative factor controls every order up to N. -/
namespace XuGap.WeightedWindows
noncomputable section
open scoped BigOperators

open WindowJets WickJets Matrix
open scoped ContDiff
open Filter Topology

variable {G I : Type} {τ : G → ℝ} {Z A R L : Matrix G G ℝ}
    {K N : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : E} {t D B P Q : ℝ} {f g : E → ℝ}

structure Travel (N : ℕ) (τ : G → ℝ) (Z : Matrix G G ℝ) : Prop where
  nn : ∀ i, 0 ≤ τ i
  one : ∀ i j, 1 ≤ Z i j
  move : ∀ i j k, k ≤ N → (τ j)^k ≤ (τ i)^k * Z i j

def pay (Z A : Matrix G G ℝ) : Matrix G G ℝ := fun i j => Z i j * A i j

variable (s : Travel N τ Z)

include s in
theorem Travel.nonneg (i j : G) : 0 ≤ Z i j := zero_le_one.trans (s.one i j)

include s in
theorem Travel.paid (a : ∀ i j, 0 ≤ A i j) (i j : G) : 0 ≤ pay Z A i j :=
  mul_nonneg (s.nonneg i j) (a i j)

include s in
theorem Travel.enlarge (a : ∀ i j, 0 ≤ A i j) (i j : G) : A i j ≤ pay Z A i j :=
  le_mul_of_one_le_left (a i j) (s.one i j)

include s in
theorem Travel.power (hd : 0 ≤ D) (i j : G) {k : ℕ} (hk : k ≤ N) :
    (D*τ j)^k ≤ (D*τ i)^k * Z i j := by
  rw [mul_pow,mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left (s.move i j k hk) (pow_nonneg hd k)

include s in
theorem Travel.source (hd : 0 ≤ D) (h : K ≤ N) (i j : G)
    (p : priced K u (D*τ j) P f) :
    priced K u (D*τ i) (Z i j*P) f := by
  have hp := (norm_nonneg _).trans (cost p)
  refine ⟨p.1,fun k hk => (p.2 k hk).trans ?_⟩
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (s.power hd i j (hk.trans h)) hp

include s in
theorem Travel.linear (ht : 0 ≤ t) (hd : 0 ≤ D) (h : K ≤ N) (i j : G)
    (p : marked K u t (D*τ j) P f) :
    marked K u t (D*τ i) (Z i j*P) f := by
  refine ⟨s.source hd h i j p.plain,fun k lo hi => (p.active k lo hi).trans ?_⟩
  rw [mul_left_comm t,← mul_assoc _ (Z i j)]
  exact mul_le_mul_of_nonneg_right (s.power hd i j (hi.trans h)) (mul_nonneg ht p.nn)

end
end XuGap.WeightedWindows
#print axioms XuGap.WeightedWindows.Travel
#print axioms XuGap.WeightedWindows.pay
#print axioms XuGap.WeightedWindows.Travel.nonneg
#print axioms XuGap.WeightedWindows.Travel.paid
#print axioms XuGap.WeightedWindows.Travel.enlarge
#print axioms XuGap.WeightedWindows.Travel.power
#print axioms XuGap.WeightedWindows.Travel.source
#print axioms XuGap.WeightedWindows.Travel.linear
