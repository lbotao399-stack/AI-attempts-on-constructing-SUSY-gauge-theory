import OppositeWeyl

/-!
#908. Integer Gram calculations with common denominators cleared.
No statement about integration, the AP fit or operator limits is postulated.
-/
namespace Strip

/-- Nonnegative binary restriction of a real Gram form. The value x is
the cross, a is the trial cost and b is the dual direction cost. -/
def Binary (a b x : Int) :=
  ∀ s t : Int, 2*(s*t*x) ≤ s*s*a+t*t*b

/-- Cauchy at the support boundary, including a null trial. -/
theorem gram (a b x : Int) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (pos : Binary a b x) : x*x ≤ a*b := by
  by_cases z : a = 0
  · subst a
    have h := pos ((b+1)*x) 1
    simp only [Int.mul_zero, Int.zero_add, Int.mul_one, Int.one_mul,
      Int.add_mul, Int.mul_assoc] at h
    have hx : 0 ≤ x*x := by
      by_cases x0 : 0 ≤ x
      · exact Int.mul_nonneg x0 x0
      · have neg : 0 ≤ -x := by omega
        simpa only [Int.neg_mul, Int.mul_neg, Int.neg_neg] using Int.mul_nonneg neg neg
    by_cases t : x*x = 0
    · omega
    have g : 1 ≤ x*x := by omega
    have hg := Int.mul_le_mul_of_nonneg_left g hb
    rw [Int.mul_one] at hg
    omega
  · have h := pos x a
    apply Int.le_of_mul_le_mul_left _ (show 0 < a by omega)
    rw [show x*a*x = a*(x*x) by ac_rfl, show x*x*a = a*(x*x) by ac_rfl,
        Int.mul_assoc a a b] at h
    omega

/-- Finite Gram bound in any vector model realizing the dual.
Maximality follows by evaluating on the representing vector. -/
theorem optimal {V : Type} (J : V → V → Int) (w : V → Int) (r : V)
    (repr : ∀ y, w y = J y r) (nn : ∀ y, 0 ≤ J y y)
    (pos : ∀ y, Binary (J y y) (J r r) (J y r)) (hr : 0 < J r r) :
    (∀ y, w y * w y ≤ J y y * J r r) ∧
    (∀ B : Int, (∀ y, w y * w y ≤ J y y * B) → J r r ≤ B) := by
  constructor
  · intro y
    rw [repr]
    exact gram _ _ _ (nn y) (nn r) (pos y)
  · intro B h
    have g := h r
    rw [repr] at g
    exact Int.le_of_mul_le_mul_left g hr

/-- Clearing the reciprocal cost for a joint eigenvalue pair in (7)-(8). -/
theorem parallel_cost (p r b q x : Nat) :
    (p+r)*q*(b*x*(b*x)) = b*b*(q*(r*(x*x)+p*(x*x))) := by
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
  omega

/-- In a sharp commuting direction L,H the ridge denominator is 1+L+H.
An arbitrary fit with slope s/d pays the optimal value plus a square. -/
theorem ridge (l h s d : Int) :
    (1+l+h)*((d-s)*(d-s)*l+s*s*(1+h)) =
      d*d*l*(1+h)+((1+l+h)*s-d*l)*((1+l+h)*s-d*l) := by
  simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub,
    Int.one_mul, Int.mul_one, Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]
  omega

/-- Exact difference between coincidence and orthogonality in (12),
after multiplying by (1+r)(1+2r). -/
theorem alias_gap (r : Nat) :
    r*(1+r)*(1+r) = r*(1+2*r)+r*r*r := by
  rw [show 2*r = r+r by omega]
  simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one, Nat.mul_assoc]
  omega

/-- Same-draw probabilities multiply both sides of (10). -/
theorem joint_price {V : Type} (samples : List V) (mass readout energy risk : V → Nat)
    (h : ∀ v ∈ samples, readout v * readout v ≤ energy v * risk v) :
    let total := (samples.map fun v => mass v * readout v).sum
    total*total ≤ (samples.map fun v => mass v * energy v).sum *
      (samples.map fun v => mass v * risk v).sum := by
  dsimp
  apply OppositeWeyl.finite_cauchy
  intro v hv
  rw [Nat.mul_mul_mul_comm (mass v) (readout v),
      Nat.mul_mul_mul_comm (mass v) (energy v)]
  exact Nat.mul_le_mul_left _ (h v hv)

/-- An axial shift in [-1,1]. Induction covers the squared wave symbol. -/
def axial : Nat → Int → Prop
  | 0, r => r = 0
  | n+1, r => axial n (r-1) ∨ axial n r ∨ axial n (r+1)

theorem light (k : Nat) (r : Int) (h : axial k r) :
    -(k : Int) ≤ r ∧ r ≤ k := by
  induction k generalizing r with
  | zero => simp only [axial] at h; omega
  | succ n ih =>
    simp only [axial] at h
    rcases h with h|h|h
    · have := ih (r-1) h
      omega
    · have := ih r h
      omega
    · have := ih (r+1) h
      omega

/-- No winding alias for a low-order term from the bump of (17). -/
theorem gap (k : Nat) (n r x u : Int)
    (hn : n > 0) (hx : 8*x=n)
    (hr : -n ≤ 64*r ∧ 64*r ≤ n)
    (hk : 64*(k:Int) < 7*n) : ¬ axial k (x-r+u*n) := by
  intro reach
  have h := light k _ reach
  by_cases b : 0 ≤ u
  · have := Int.mul_nonneg b (Int.le_of_lt hn)
    omega
  · have hu := Int.mul_le_mul_of_nonneg_right (show u ≤ -1 by omega) (Int.le_of_lt hn)
    rw [Int.neg_mul, Int.one_mul] at hu
    omega

#print axioms gram
#print axioms optimal
#print axioms parallel_cost
#print axioms ridge
#print axioms alias_gap
#print axioms joint_price
#print axioms light
#print axioms gap
end Strip
