import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace D06R122FaceGate

/-- Marked and unmarked deterministic and actual character prices, with a single cost per marked edge. -/
theorem active_price (D d : ℝ) (hd : 0 ≤ d) (hD : d ≤ D) :
    D^2+4*(26/3)*D*d+(3/10)*(4/(95/100))^2*(D/2+(26/3)*d)^2 ≤
      (234/100)*D^2+481*D*d := by
  nlinarith [mul_nonneg hd (sub_nonneg.mpr hD), sq_nonneg D, mul_nonneg hd (le_trans hd hD)]

theorem half_price (D : ℝ) : D^2+(3/10)*(4/(95/100))^2*(D/2)^2 ≤ (234/100)*D^2 := by
  nlinarith [sq_nonneg D]

theorem laplace_high : let q : ℝ := 22/25; let v : ℝ := 269/250; let h : ℝ := 1-q^2;
    v-v^3/6+v^5/120-v^7/5040>q ∧ (4749/10000:ℝ)^2<h ∧
    (3-2*q^2)*(1+2*v/(314/100))/(h*(4749/10000))+2*q/((314/100)*h)<127/5 := by norm_num

theorem laplace_low : let q : ℝ := 11/50; let h : ℝ := 1-q^2;
    (97/100:ℝ)^2<h ∧ 2*(3-2*q^2)/(h*(97/100))+q/h<7 := by norm_num

theorem convex_cost (A t : ℝ) (ha : 0 ≤ A) (h0 : 1/4 ≤ t) (h1 : t ≤ 1)
    (hl : A ≤ (7/3)+(127/15-7/3)*(4*t-1)/3) :
    4*A+(3/10)*(4/(95/100))^2*(A+A^2) ≤ 463*t := by
  set B : ℝ := (7/3)+(127/15-7/3)*(4*t-1)/3 with hB
  have hab : A ≤ B := hl
  have hba : 0 ≤ B := le_trans ha hab
  have hs : A^2 ≤ B^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hab) (add_nonneg hba ha)]
  have hb : 4*B+(3/10)*(4/(95/100))^2*(B+B^2) ≤ 463*t := by
    rw [hB]
    nlinarith [mul_nonneg (sub_nonneg.mpr h0) (sub_nonneg.mpr h1)]
  nlinarith

theorem local_magnetic : (20:ℝ)/(9*2800) < (29/1000:ℝ)^2 ∧
    4*(16/100/2+(26/3)*(29/1000))/(95/100) < (14/10:ℝ) := by norm_num

theorem base_shell : (234/100:ℝ)*(60/100)/(4*(27/100)*(39/10)) +
    463/(2800*(27/100)) < 95/100 := by norm_num

theorem further_price : (463/2800:ℝ)*(223/100) < 37/100 := by norm_num

theorem individual_earning : (22/25:ℝ)*(107/250)=1177/3125 ∧
    (22/25:ℝ)*(107/250)-37/100 > 6/1000 ∧
    8*(22/25:ℝ)*(107/250)>3 := by norm_num

theorem maximum_tilt (q r t : ℝ) (hq : 0 ≤ q) (hr : 0 < r) (ht : t ≤ r) :
    t*(q/r) ≤ q := by rw [← mul_div_assoc, div_le_iff₀ hr]; nlinarith [mul_nonneg hq (sub_nonneg.mpr ht)]

theorem large_family (l : ℝ) (hl : 1 ≤ l) :
    (22/25:ℝ)*(107/250)*l - (37/100)*(l-1) ≥
      (22/25)*(107/250) + (6/1000)*(l-1) := by linarith

theorem global_budget : (234/100+481:ℝ)*(60/100)^2/(4*(27/100)*(39/10)) < 42 ∧
    (1/10:ℝ)*500 - 42 > 1 ∧ (78/100:ℝ)*(107/250)/4 > 8/100 := by norm_num

theorem union_step (prior phi : ℝ) : 1 - (1-prior)*(1-phi) = prior+phi-prior*phi := by ring

theorem distributed_square : let d : ℝ := 1/1000; let L : ℝ := 32;
    (27/100)*(8*L*d)+(39/10)*2*d<60/100 ∧ d/L<1/2800 ∧ d>1/2800 := by norm_num

#print axioms active_price
#print axioms half_price
#print axioms laplace_high
#print axioms laplace_low
#print axioms convex_cost
#print axioms local_magnetic
#print axioms base_shell
#print axioms further_price
#print axioms individual_earning
#print axioms maximum_tilt
#print axioms large_family
#print axioms global_budget
#print axioms union_step
#print axioms distributed_square
end D06R122FaceGate
