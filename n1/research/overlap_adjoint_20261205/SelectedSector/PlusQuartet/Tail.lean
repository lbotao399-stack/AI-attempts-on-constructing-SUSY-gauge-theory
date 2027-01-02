import PlusQuartet.Comparison

/-! A finite weighted inequality. It also covers zero rows, where no division by a positive number is available. -/
namespace XuGap.PlusQuartet
noncomputable section
open scoped BigOperators

section
variable {ι : Type} [Fintype ι] (p : ι → ℝ) (m f g : ι → ι → ℝ)
    (p0 : ∀ i, 0 ≤ p i) (m0 : ∀ i j, 0 ≤ m i j)
    (right : ∀ i, (∑ j, m i j) = p i) (left : ∀ j, (∑ i, m i j) = p j)
    (est : ∀ i j, p i*p j ≤ m i j + 2*(∑ k, m i k * m k j / p k))
    (f0 : ∀ i j, 0 ≤ f i j) (g0 : ∀ i j, 0 ≤ g i j)
    (mono : ∀ i j, f i j ≤ g i j) (legs : ∀ i j k, f i j ≤ g i k + g k j)

include p0 m0
omit [Fintype ι] in
theorem path_nonneg (i j k : ι) : 0 ≤ m i k * m k j / p k :=
  div_nonneg (mul_nonneg (m0 _ _) (m0 _ _)) (p0 _)

include g0

theorem path_first (i k : ι) (h : (∑ j, m k j) = p k) :
    (∑ j, g i k * (m i k * m k j / p k)) ≤ g i k * m i k := by
  rw [← Finset.mul_sum,← Finset.sum_div,← Finset.mul_sum,h]
  apply mul_le_mul_of_nonneg_left _ (g0 i k)
  rcases (p0 k).eq_or_lt with a|a
  · simpa only [← a,mul_zero,div_zero] using m0 i k
  rw [mul_div_cancel_right₀ _ a.ne']

theorem path_last (k j : ι) (h : (∑ i, m i k) = p k) :
    (∑ i, g k j * (m i k * m k j / p k)) ≤ g k j * m k j := by
  rw [← Finset.mul_sum,← Finset.sum_div,← Finset.sum_mul,h]
  apply mul_le_mul_of_nonneg_left _ (g0 k j)
  rcases (p0 k).eq_or_lt with a|a
  · simpa only [← a,zero_mul,div_zero] using m0 k j
  rw [mul_div_cancel_left₀ _ a.ne']

include right left

theorem transport :
    (∑ i, ∑ j, ∑ k, (g i k + g k j) * (m i k * m k j / p k)) ≤
    2*∑ i, ∑ j, g i j * m i j := by
  simp_rw [add_mul,Finset.sum_add_distrib]
  rw [two_mul]
  apply add_le_add
  · refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun k _ => path_first p m g p0 m0 g0 i k (right k)
  rw [Finset.sum_comm,Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun i j => g i j * m i j)]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun k _ => path_last p m g p0 m0 g0 k j (left k)

include f0 est mono legs

theorem compare :
    (∑ i, ∑ j, f i j * (p i*p j)) ≤ 5*∑ i, ∑ j, g i j * m i j := by
  have a (i j : ι) : f i j * (p i*p j) ≤
      g i j * m i j + 2*(∑ k, (g i k + g k j) * (m i k * m k j / p k)) := by
    refine (mul_le_mul_of_nonneg_left (est i j) (f0 i j)).trans ?_
    rw [mul_add,mul_left_comm (f i j) 2,Finset.mul_sum]
    exact add_le_add (mul_le_mul_of_nonneg_right (mono i j) (m0 _ _))
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ =>
        mul_le_mul_of_nonneg_right (legs i j k) (path_nonneg p m p0 m0 _ _ _)) (by norm_num))
  have b := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ => a i j
  simp_rw [Finset.sum_add_distrib,← Finset.mul_sum] at b
  linarith only [b,transport p m g p0 m0 right left g0]

end

/-! Separation at twice the distance for independent diagonal samples bounds the weight of actual distinct pairs from below. The distance can ignore color. -/
section
open ActualFiniteSU2OverlapU01
open ChiralQuartet (minor diagonal)
variable (r : ActualU1FiniteRegulator) (A : r.gaugeConfig)
local notation "J" => Site r.geometry.n × Fin 3
local notation "d" => diagonal A
local notation "W" => weight r A

def independent (i j : J) := W * (d i * d j)

theorem cost (f g : J → J → ℝ) (f0 : ∀ i j, 0 ≤ f i j) (g0 : ∀ i j, 0 ≤ g i j)
    (mono : ∀ i j, f i j ≤ g i j) (legs : ∀ i j k, f i j ≤ g i k + g k j) :
    (∑ i, ∑ j, f i j * independent r A i j) ≤ 5*∑ i, ∑ j, g i j * joint r A i j := by
  simp_rw [independent,restrict r A,fun x y : ℝ => mul_left_comm x W y,← Finset.mul_sum]
  rcases (nonnegative r A).eq_or_lt with u|u
  · simp [← u]
  have a := ((active r A).mp u).1.ne'
  have b := positive_row r A u
  have right (i : J) : (∑ j, minor A i j) = d i := by
    rw [marginal r.beta A a,b]
    ring
  have left (j : J) : (∑ i, minor A i j) = d j := by
    simp_rw [fun i => ChiralQuartet.symm r.beta A a i j]
    exact right j
  rw [mul_left_comm (5:ℝ) W]
  exact mul_le_mul_of_nonneg_left
    (compare d (minor A) f g (ChiralQuartet.diagonal_nonnegative A)
      (ChiralQuartet.nonnegative r.beta A a) right left
      (fun i j => dominate r.beta A a i j b) f0 g0 mono legs) u.le

variable (separation : Site r.geometry.n × Fin 3 → Site r.geometry.n × Fin 3 → ℝ) (h : ℝ)

def far (p : J → J → ℝ) := ∑ i, ∑ j, if h ≤ separation i j then p i j else 0

theorem far_upper :
    far r separation h (joint r A) ≤ far r separation h (independent r A) := by
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  split
  · exact (upper r A i j).2
  exact le_rfl

theorem far_lower (h0 : 0 ≤ h) (tri : ∀ i j k, separation i j ≤ separation i k + separation k j) :
    far r separation (2*h) (independent r A) ≤ 5*far r separation h (joint r A) := by
  let c (s : ℝ) (i j : J) : ℝ := if s ≤ separation i j then 1 else 0
  have cp (s) (i j : J) : 0 ≤ c s i j := by unfold c; split <;> norm_num
  have mono (i j : J) : c (2*h) i j ≤ c h i j := by
    unfold c
    split_ifs <;> linarith
  have legs (i j k : J) : c (2*h) i j ≤ c h i k + c h k j := by
    have a := tri i j k
    unfold c
    split_ifs <;> linarith
  simpa only [far,c,ite_mul,one_mul,zero_mul] using
    cost r A (c (2*h)) (c h) (cp _) (cp _) mono legs

theorem far_hit (h0 : 0 < h) (tri : ∀ i j k, separation i j ≤ separation i k + separation k j)
    (self : ∀ i, separation i i = 0)
    (hit : 0 < far r separation (2*h) (independent r A)) :
    ∃ i j : J, h ≤ separation i j ∧ i ≠ j ∧
      0 < ((gaugeDensity r.beta A:ℂ) * ChiralQuartet.observed A i j).re := by
  by_contra! bad
  have t : far r separation h (joint r A) ≤ 0 := by
    refine Finset.sum_nonpos fun i _ => Finset.sum_nonpos fun j _ => ?_
    split
    · rename_i b
      have a : i ≠ j := by rintro rfl; exact h0.not_ge ((self i) ▸ b)
      have v := bad i j b a
      rw [law r A i j a,Complex.ofReal_re] at v
      exact v
    exact le_rfl
  linarith only [far_lower r A separation h h0.le tri,t,hit]

end

end
end XuGap.PlusQuartet
#print axioms XuGap.PlusQuartet.path_nonneg
#print axioms XuGap.PlusQuartet.path_first
#print axioms XuGap.PlusQuartet.path_last
#print axioms XuGap.PlusQuartet.transport
#print axioms XuGap.PlusQuartet.compare
#print axioms XuGap.PlusQuartet.independent
#print axioms XuGap.PlusQuartet.cost
#print axioms XuGap.PlusQuartet.far
#print axioms XuGap.PlusQuartet.far_upper
#print axioms XuGap.PlusQuartet.far_lower
#print axioms XuGap.PlusQuartet.far_hit
