import XuGap.MassTransport
import XuGap.SeriesBudget

/-!
# The dyadic band and its exact normalization

The factor 2^(-d) is the ratio per step after paying for both
angular coordinates and all free spinor slots. Only positive
arguments of natural powers enter.
-/
noncomputable section
open Filter MeasureTheory Real Set Topology
namespace XuGap

def momentScale (b : ℝ) (j : ℕ) := b / (2:ℝ)^j

theorem momentScale_pos {b : ℝ} (hb : 0 < b) (j : ℕ) : 0 < momentScale b j :=
  div_pos hb (by positivity)

theorem momentScale_anti {b : ℝ} (hb : 0 < b) : Antitone (momentScale b) := by
  intro i j h
  exact div_le_div_of_nonneg_left hb.le (by positivity : 0 < (2:ℝ)^i)
    (pow_le_pow_right₀ (by norm_num) h)

theorem momentScale_le {b : ℝ} (hb : 0 < b) (j : ℕ) : momentScale b j ≤ b :=
  (momentScale_anti hb (Nat.zero_le j)).trans_eq (by simp [momentScale])

theorem momentScale_limit (b : ℝ) : Tendsto (momentScale b) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2))

theorem momentScale_shift (b : ℝ) (j k : ℕ) :
    2^k*momentScale b (j+k) = momentScale b j := by
  unfold momentScale
  rw [pow_add]
  field_simp
  ring

theorem momentScale_succ (b : ℝ) (j : ℕ) :
    momentScale b (j+1) = momentScale b j / 2 := by
  unfold momentScale
  rw [pow_succ,div_div]

theorem moment_ratio {p q d : ℕ} (hp : p = q+2+d)
    {b : ℝ} (hb : 0 < b) (j k : ℕ) (A U : ℝ) :
    A*((2:ℝ)^k)^(q+2)*U / momentScale b j^p =
      A*((1/2:ℝ)^d)^k*(U / momentScale b (j+k)^p) := by
  have he := momentScale_pos hb (j+k)
  rw [← momentScale_shift b j k,mul_pow,
    show ((2:ℝ)^k)^p = ((2:ℝ)^k)^(q+2)*((2:ℝ)^k)^d by rw [hp,pow_add],
    ← pow_mul (1/2:ℝ),Nat.mul_comm d k,pow_mul,div_pow,one_pow,div_pow,one_pow]
  field_simp
  ring

def restColumn (μ : Measure (ℝ × Spatial)) (b : ℝ) (p : ℕ) (j : ℕ) :=
  let s := momentScale b j
  μ.real (massRange s (Ioi ((s/2)^2)) (3*s)) / s^p

def lowColumn (μ : Measure (ℝ × Spatial)) (b : ℝ) (p : ℕ) (j k : ℕ) :=
  μ.real (massRange (momentScale b (j+k)) univ (momentScale b j)) / momentScale b j^p

theorem lowColumn_zero (μ : Measure (ℝ × Spatial)) (b : ℝ) (p j : ℕ) :
    lowColumn μ b p j 0 = μ.real (futureCap (momentScale b j)) / momentScale b j^p := by
  have e (s : ℝ) : massRange s univ s = futureCap s := by
    ext x
    refine ⟨fun h => h.1,fun h => ⟨h,?_,trivial⟩⟩
    have ht : 0 ≤ x.1 := (norm_nonneg _).trans h.1
    exact (sub_le_self _ (sq_nonneg _)).trans (pow_le_pow_left₀ ht h.2 2)
  simp only [lowColumn,Nat.add_zero,e]

#print axioms XuGap.momentScale_pos
#print axioms XuGap.momentScale_anti
#print axioms XuGap.momentScale_le
#print axioms XuGap.momentScale_limit
#print axioms XuGap.momentScale_shift
#print axioms XuGap.momentScale_succ
#print axioms XuGap.moment_ratio
#print axioms XuGap.lowColumn_zero
end XuGap
