import ChargeLimit.ProbeAbsorb

/-! Scalar bound on the part of the differentiated numerator outside the small ball. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Thermal

open Laplace (action prefactor mean partition heat rate Vanishes)
open TreeHaar (Free fill)
open Haar (law)
variable {N : ℕ+} {c : SU2 → ℝ} {s t β ε κ : ℝ}

namespace Insertion
variable {v : Space N → ℝ} {u : Mark N} {C a x l b y : ℝ}

lemma shift (β t x y z : ℝ) (hb : 0 < β) :
    |(y+t*z)*Real.exp (-β*(t*x))-y| ≤
      |t| * (|z| + β*|y*x|) * Real.exp |-β*(t*x)| := by
  let w := -β*(t*x)
  have he : |Real.exp w| ≤ Real.exp |w| := by
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (le_abs_self _)
  rw [show (y+t*z)*Real.exp (-β*(t*x))-y = t*z*Real.exp w + y*(Real.exp w - 1) by
    unfold w; ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul (t*z),abs_mul t z,abs_mul y,abs_mul y x]
  apply (add_le_add (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ |t| * |z|))
    (mul_le_mul_of_nonneg_left (expdiff w) (abs_nonneg y))).trans_eq
  unfold w
  rw [abs_mul (-β),abs_neg,abs_of_pos hb,abs_mul t x]
  ring

lemma mixed (hκ : 0 < κ) (hv : y^2 ≤ C*a) (ha : κ*t^2 ≤ a) :
    |y*(l+t*b)| ≤ |y*l| + ((κ⁻¹+C)*a)*|b| := by
  rw [mul_add,← mul_assoc y t b]
  apply (abs_add_le _ _).trans
  rw [abs_mul (y*t)]
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  have ht : t^2 ≤ κ⁻¹*a := (le_inv_mul_iff₀ hκ).mpr ha
  rw [abs_le,add_mul]
  constructor <;> nlinarith only [hv,ht,sq_nonneg t,sq_nonneg y,sq_nonneg (t+y),sq_nonneg (t-y)]

def cost (C κ : ℝ) := 8*(κ⁻¹+C)

lemma damped {z : ℝ} (hb : 0 < β) (hκ : 0 < κ) (hC : 0 < C) (ha0 : 0 ≤ a)
    (hv : y^2 ≤ C*a) (ha : κ*t^2 ≤ a) :
    |z| + β*|y*(l+t*b)| ≤
      (|z| + cost C κ * |b| + β*|y*l|) * Real.exp (β*a/8) := by
  have hr := Real.one_le_exp_iff.mpr (by positivity : 0 ≤ β*a/8)
  have hd : β*a ≤ 8*Real.exp (β*a/8) := by linarith only [Real.add_one_le_exp (β*a/8)]
  have hs := mul_le_mul_of_nonneg_right hd
    (by positivity : 0 ≤ (κ⁻¹+C)*|b|)
  have hu := le_mul_of_one_le_right (abs_nonneg z) hr
  have hl := le_mul_of_one_le_right (mul_nonneg hb.le (abs_nonneg (y*l))) hr
  unfold cost
  linarith only [hu,hl,hs,mul_le_mul_of_nonneg_left (mixed (l:=l) (b:=b) hκ hv ha) hb.le]

end Insertion

end ChargeLimit.Thermal
