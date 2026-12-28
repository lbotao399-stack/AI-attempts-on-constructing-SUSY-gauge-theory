import XuGap.NullMesh

/-!
# Two coordinates suffice to choose a boost direction

Record which coordinate has modulus at least one half, together
with its sign. In that chart the two other coordinates control
the difference of the omitted coordinates by the sphere equation.
-/
noncomputable section
open Real
namespace XuGap

theorem axis_large (x : Spatial) (hx : ‖x‖ = 1) :
    ∃ i : Fin 3, 1/2 ≤ |x i| := by
  by_contra! h
  have hs (i : Fin 3) : (x i)^2 ≤ (1/2:ℝ)^2 :=
    (sq_abs _).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) (h i).le 2)
  have he := spatial_sq x
  rw [hx] at he
  linarith [hs 0, hs 1, hs 2]

theorem axis_cycle (x : Spatial) (i : Fin 3) :
    ‖x‖^2 = (x i)^2 + (x (i+1))^2 + (x (i+2))^2 := by
  rw [spatial_sq]
  fin_cases i
  · rfl
  · change _ = (x 1)^2 + (x 2)^2 + (x 0)^2
    ring
  · change _ = (x 2)^2 + (x 0)^2 + (x 1)^2
    ring

theorem axis_sq_cost {x y t : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (h : |x-y| ≤ t) :
    |x^2-y^2| ≤ 2*t := by
  rw [sq_sub_sq,abs_mul]
  exact mul_le_mul ((abs_add_le x y).trans (by linarith)) h
    (abs_nonneg _) (by norm_num)

theorem axis_missing {x y : Spatial} (i : Fin 3)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (ha : 1/2 ≤ |x i|) (hb : 1/2 ≤ |y i|) (hs : 0 ≤ x i ↔ 0 ≤ y i)
    {t : ℝ} (h₁ : |(x-y) (i+1)| ≤ t) (h₂ : |(x-y) (i+2)| ≤ t) :
    |(x-y) i| ≤ 4*t := by
  have hp : 1 ≤ |x i+y i| := by
    by_cases h : 0 ≤ x i
    · have h' := hs.mp h
      rw [abs_of_nonneg h] at ha
      rw [abs_of_nonneg h'] at hb
      rw [abs_of_nonneg (add_nonneg h h')]
      linarith
    have h' := mt hs.mpr h
    rw [abs_of_neg (lt_of_not_ge h)] at ha
    rw [abs_of_neg (lt_of_not_ge h')] at hb
    rw [abs_of_neg (add_neg (lt_of_not_ge h) (lt_of_not_ge h'))]
    linarith
  have hc (j : Fin 3) (h : |(x-y) j| ≤ t) : |(x j)^2-(y j)^2| ≤ 2*t :=
    axis_sq_cost ((spatial_abs x _).trans_eq hx) ((spatial_abs y _).trans_eq hy) h
  have h₃ := abs_le.mp (hc _ h₁)
  have h₄ := abs_le.mp (hc _ h₂)
  have he := axis_cycle x i
  have hf := axis_cycle y i
  rw [hx] at he
  rw [hy] at hf
  change |x i-y i| ≤ _
  refine (le_mul_of_one_le_left (abs_nonneg _) hp).trans ?_
  rw [← abs_mul,← sq_sub_sq,abs_le]
  constructor <;> linarith

theorem axis_distance {x y : Spatial} (i : Fin 3)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (ha : 1/2 ≤ |x i|) (hb : 1/2 ≤ |y i|) (hs : 0 ≤ x i ↔ 0 ≤ y i)
    {t : ℝ} (h₁ : |(x-y) (i+1)| ≤ t) (h₂ : |(x-y) (i+2)| ≤ t) :
    ‖x-y‖^2 ≤ 18*t^2 := by
  have h₀ := axis_missing i hx hy ha hb hs h₁ h₂
  have sq (j : Fin 3) (r : ℝ) (h : |(x-y) j| ≤ r) : ((x-y) j)^2 ≤ r^2 :=
    (sq_abs _).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) h 2)
  rw [axis_cycle (x-y) i]
  linarith [sq _ _ h₀, sq _ _ h₁, sq _ _ h₂]

#print axioms XuGap.axis_large
#print axioms XuGap.axis_cycle
#print axioms XuGap.axis_sq_cost
#print axioms XuGap.axis_missing
#print axioms XuGap.axis_distance
end XuGap
