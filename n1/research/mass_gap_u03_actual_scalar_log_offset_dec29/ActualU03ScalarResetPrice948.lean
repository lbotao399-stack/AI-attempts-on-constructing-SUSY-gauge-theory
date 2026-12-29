import Mathlib

/-! The original offset (7) is a sum of the actual Haar bond
normalizer, axial chart measure, precision determinant, paired-line
Gram logarithm and short scalar constants. Counts are literal:
four coarse links per site and 3 L^4+1 non-tree fine links. -/
noncomputable section
namespace XuGap.ActualU03ScalarResetPrice948

def resetOffset (V L β Z j₀ precisionLog gramLog shortSum:ℝ) :=
  -(4*V)*Real.log Z +
  ((3*L^4+1)*V)*Real.log ((2*Real.pi/β)^((3:ℝ)/2)*j₀) -
  precisionLog/2 + gramLog + shortSum

theorem bond_log (β Z d D :ℝ) (hβ:0<β) (hd:0<d) (hD:0<D)
    (hlo : d*β^(-(3:ℝ)/2) ≤ Z)
    (hhi : Z ≤ D*β^(-(3:ℝ)/2)) :
    Real.log d ≤ Real.log Z + (3/2:ℝ)*Real.log β ∧
    Real.log Z + (3/2:ℝ)*Real.log β ≤ Real.log D := by
  have hb : 0<β^(-(3:ℝ)/2):=Real.rpow_pos_of_pos hβ _
  have hz : 0<Z:=(mul_pos hd hb).trans_le hlo
  have low:=Real.strictMonoOn_log.monotoneOn (show d*β^(-(3:ℝ)/2)∈Set.Ioi 0 from mul_pos hd hb) (show Z∈Set.Ioi 0 from hz) hlo
  have high:=Real.strictMonoOn_log.monotoneOn (show Z∈Set.Ioi 0 from hz) (show D*β^(-(3:ℝ)/2)∈Set.Ioi 0 from mul_pos hD hb) hhi
  rw [Real.log_mul hd.ne' hb.ne',Real.log_rpow hβ] at low
  rw [Real.log_mul hD.ne' hb.ne',Real.log_rpow hβ] at high
  constructor <;> linarith

theorem chart_log (β j₀:ℝ) (hβ:0<β) (hj:0<j₀):
    Real.log ((2*Real.pi/β)^((3:ℝ)/2)*j₀)=
    (3/2:ℝ)*(Real.log (2*Real.pi)-Real.log β)+Real.log j₀ := by
  have h : 0<2*Real.pi/β := div_pos (by positivity) hβ
  rw [Real.log_mul (Real.rpow_pos_of_pos h _).ne' hj.ne',Real.log_rpow h,
      Real.log_div (by positivity : 2*Real.pi≠0) hβ.ne']

theorem reset_offset_bound (V L β Z j₀ precisionLog gramLog shortSum B C P G S:ℝ)
    (hV:0≤V)
    (hb:|Real.log Z|≤B)
    (hc:|Real.log ((2*Real.pi/β)^((3:ℝ)/2)*j₀)|≤C)
    (hp:|precisionLog|≤P*V)
    (hg:|gramLog|≤G*V) (hs:|shortSum|≤S*V) :
    |resetOffset V L β Z j₀ precisionLog gramLog shortSum| ≤
    (4*B+(3*L^4+1)*C+P/2+G+S)*V := by
  unfold resetOffset
  have hB:|-(4*V)*Real.log Z|≤4*V*B := by
    rw [abs_mul,abs_neg,abs_of_nonneg (show 0≤4*V by positivity)]
    exact mul_le_mul_of_nonneg_left hb (by positivity)
  have hC:|((3*L^4+1)*V)*Real.log ((2*Real.pi/β)^((3:ℝ)/2)*j₀)|≤((3*L^4+1)*V)*C := by
    rw [abs_mul,abs_of_nonneg (show 0≤(3*L^4+1)*V by positivity)]
    exact mul_le_mul_of_nonneg_left hc (by positivity)
  have hP:|-(precisionLog/2)|≤P*V/2 := by rw [abs_neg,abs_div,abs_of_nonneg (by norm_num:0≤(2:ℝ))]; linarith
  rw [sub_eq_add_neg]
  linarith only [abs_add_le (-(4*V)*Real.log Z+((3*L^4+1)*V)*Real.log ((2*Real.pi/β)^((3:ℝ)/2)*j₀)+ -(precisionLog/2)+gramLog) shortSum,
    abs_add_le (-(4*V)*Real.log Z+((3*L^4+1)*V)*Real.log ((2*Real.pi/β)^((3:ℝ)/2)*j₀)+ -(precisionLog/2)) gramLog,
    abs_add_le (-(4*V)*Real.log Z+((3*L^4+1)*V)*Real.log ((2*Real.pi/β)^((3:ℝ)/2)*j₀)) (-(precisionLog/2)),
    abs_add_le (-(4*V)*Real.log Z) (((3*L^4+1)*V)*Real.log ((2*Real.pi/β)^((3:ℝ)/2)*j₀)),
    hB,hC,hP,hg,hs]

end XuGap.ActualU03ScalarResetPrice948
end

#print axioms XuGap.ActualU03ScalarResetPrice948.bond_log
#print axioms XuGap.ActualU03ScalarResetPrice948.chart_log
#print axioms XuGap.ActualU03ScalarResetPrice948.reset_offset_bound
