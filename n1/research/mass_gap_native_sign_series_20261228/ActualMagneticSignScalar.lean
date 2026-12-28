import XuGap.ActualMagneticGraphSeries
open XuGap.ActualMagneticGraphSeries
set_option maxHeartbeats 2000000
namespace XuGap.ActualMagneticSignScalar
noncomputable section
open scoped BigOperators
open Polynomial

theorem choose_recurrence (r:ℝ) (n:ℕ) :
    ((n:ℝ)+1)*Ring.choose r (n+1) = (r-n)*Ring.choose r n := by
  have h := Ring.descPochhammer_eq_factorial_smul_choose r (n+1)
  rw [descPochhammer_succ_right] at h
  simp only [smeval_mul,smeval_sub,smeval_X,npow_one,nsmul_eq_mul] at h
  rw [Ring.descPochhammer_eq_factorial_smul_choose, nsmul_eq_mul] at h
  rw [← Polynomial.C_eq_natCast, Polynomial.smeval_C] at h
  simp only [npow_zero,zsmul_one,Int.cast_natCast] at h
  have hF : (0:ℝ)<n.factorial := by positivity
  rw [Nat.factorial_succ] at h
  push_cast at h
  have he : (n.factorial:ℝ)*(((n:ℝ)+1)*Ring.choose r (n+1) - (r-n)*Ring.choose r n)=0 := by
    linarith only [h]
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hF.ne')
theorem signCoeff_recurrence (n:ℕ) :
    ((n:ℝ)+1)*signCoeff (n+1) = ((-1:ℝ)/2-n)*signCoeff n := by
  have h := Nat.succ_mul_centralBinom_succ n
  have hc : ((n:ℝ)+1)*(Nat.choose (2*(n+1)) (n+1):ℝ) =
    2*(2*(n:ℝ)+1)*(Nat.choose (2*n) n:ℝ) := by
    exact_mod_cast h
  unfold signCoeff
  rw [pow_succ (-1:ℝ),pow_succ (4:ℝ)]
  field_simp
  linear_combination -(4:ℝ)^n*(-1:ℝ)^n * hc * 2

theorem signCoeff_choose (n:ℕ) : signCoeff n=Ring.choose ((-1:ℝ)/2) n := by
  induction n with
  | zero => simp [signCoeff_zero,Ring.choose_zero_right]
  | succ n ih =>
    have h := signCoeff_recurrence n
    rw [ih] at h
    have h' := choose_recurrence ((-1:ℝ)/2) n
    have hz : ((n:ℝ)+1) ≠ 0 := by positivity
    exact (mul_left_cancel₀ hz) (h.trans h'.symm)
theorem minusOne_choose (n:ℕ) : Ring.choose (-1:ℝ) n=(-1:ℝ)^n := by
  induction n with
  | zero => simp [Ring.choose_zero_right]
  | succ n ih =>
    have h := choose_recurrence (-1:ℝ) n
    rw [ih] at h
    have hz : ((n:ℝ)+1) ≠ 0 := by positivity
    apply mul_left_cancel₀ hz
    rw [h,pow_succ]
    ring

theorem signCoeff_convolution (n:ℕ) :
    (∑ ij ∈ Finset.antidiagonal n, signCoeff ij.1 * signCoeff ij.2)=(-1:ℝ)^n := by
  simp_rw [signCoeff_choose]
  rw [← Ring.add_choose_eq n (Commute.all _ _),show (-1:ℝ)/2+(-1:ℝ)/2 = -1 by norm_num]
  exact minusOne_choose n
def scalarSignSeries (x:ℝ) : ℝ := ∑' n:ℕ,signCoeff n*x^n

theorem scalarSignSeries_norm_summable (x:ℝ) (hx:|x|<1) :
    Summable (fun n:ℕ=>‖signCoeff n*x^n‖) := by
  have h : Summable (fun n:ℕ=>|x|^n) := summable_geometric_of_norm_lt_one (by simpa using hx)
  apply Summable.of_nonneg_of_le (fun _=>norm_nonneg _) _ h
  intro n
  rw [Real.norm_eq_abs,abs_mul,abs_pow]
  exact (mul_le_mul_of_nonneg_right (signCoeff_abs_le n) (by positivity)).trans_eq (one_mul _)

theorem scalarSignSeries_sq (x:ℝ) (hx:|x|<1) :
    scalarSignSeries x * scalarSignSeries x = (1+x)⁻¹ := by
  have hn := scalarSignSeries_norm_summable x hx
  have hs := Summable.of_norm hn
  unfold scalarSignSeries
  rw [hs.tsum_mul_tsum_eq_tsum_sum_antidiagonal hs (summable_mul_of_summable_norm hn hn)]
  have hconv (n:ℕ) : (∑ ij ∈ Finset.antidiagonal n,
      (signCoeff ij.1*x^ij.1)*(signCoeff ij.2*x^ij.2)) = (-x)^n := by
    calc
      _ = (∑ ij ∈ Finset.antidiagonal n, signCoeff ij.1*signCoeff ij.2)*x^n := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro ij hij
        rw [show n=ij.1+ij.2 from (Finset.mem_antidiagonal.mp hij).symm,pow_add]
        ring
      _ = _ := by rw [signCoeff_convolution,←mul_pow]; simp
  simp_rw [hconv]
  have hr : ‖-x‖<1 := by simpa using hx
  rw [tsum_geometric_of_norm_lt_one hr]
  ring_nf

theorem scalarSignSeries_zero : scalarSignSeries 0=1 := by
  unfold scalarSignSeries
  have h := Summable.of_norm (scalarSignSeries_norm_summable 0 (by norm_num))
  rw [h.tsum_eq_zero_add]
  simp [signCoeff_zero]

theorem scalarSignSeries_continuousOn (q:ℝ) (hq:0≤q) (hq1:q<1) :
    ContinuousOn scalarSignSeries (Set.Icc (-q) q) := by
  unfold scalarSignSeries
  apply continuousOn_tsum (u:=fun n:ℕ=>q^n) (fun n=> (continuous_const.mul (continuous_id.pow n)).continuousOn)
    (summable_geometric_of_norm_lt_one (by simpa [Real.norm_eq_abs, abs_of_nonneg hq] using hq1))
  intro n x hx
  rw [Real.norm_eq_abs,abs_mul,abs_pow]
  calc
    _ ≤ 1*|x|^n := mul_le_mul_of_nonneg_right (signCoeff_abs_le n) (by positivity)
    _ ≤ q^n := by rw [one_mul]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr hx) _

theorem scalarSignSeries_pos (x:ℝ) (hx:|x|<1) : 0<scalarSignSeries x := by
  let q:=|x|
  have hC:=scalarSignSeries_continuousOn q (abs_nonneg _) hx
  have hxmem : x∈Set.Icc (-q) q := ⟨neg_abs_le _,le_abs_self _⟩
  have h0mem : (0:ℝ)∈Set.Icc (-q) q := ⟨by dsimp [q]; linarith [abs_nonneg x],abs_nonneg _⟩
  by_contra hn
  have hmem : (0:ℝ)∈Set.Icc (scalarSignSeries x) (scalarSignSeries 0) :=
    ⟨le_of_not_gt hn, by rw [scalarSignSeries_zero]; norm_num⟩
  obtain ⟨y,hy,he⟩:=isPreconnected_Icc.intermediate_value hxmem h0mem hC hmem
  have hyq : |y|≤q := abs_le.mpr hy
  have hs:=scalarSignSeries_sq y (hyq.trans_lt hx)
  rw [he,zero_mul] at hs
  have hpos : 0<1+y := by have hh:=abs_lt.mp (hyq.trans_lt hx); linarith
  exact (inv_pos.mpr hpos).ne' hs.symm

theorem scalarSignSeries_eq_inv_sqrt (x:ℝ) (hx:|x|<1) :
    scalarSignSeries x = (Real.sqrt (1+x))⁻¹ := by
  have hp : 0<1+x := by have h:=abs_lt.mp hx; linarith
  have hs:=scalarSignSeries_sq x hx
  have hpos := scalarSignSeries_pos x hx
  have hsq := Real.mul_self_sqrt hp.le
  have hroot := Real.sqrt_pos.2 hp
  have he : scalarSignSeries x * Real.sqrt (1+x)=1 := by
    have hps : 0<scalarSignSeries x * Real.sqrt (1+x) := mul_pos hpos hroot
    have h : (scalarSignSeries x * Real.sqrt (1+x))^2=1 := by
      rw [mul_pow,pow_two (scalarSignSeries x), hs,pow_two,hsq,inv_mul_cancel₀ hp.ne']
    nlinarith
  rw [←one_div]
  exact (eq_div_iff hroot.ne').2 he
end
end XuGap.ActualMagneticSignScalar
#print axioms XuGap.ActualMagneticSignScalar.choose_recurrence
#print axioms XuGap.ActualMagneticSignScalar.signCoeff_recurrence
#print axioms XuGap.ActualMagneticSignScalar.signCoeff_choose
#print axioms XuGap.ActualMagneticSignScalar.minusOne_choose
#print axioms XuGap.ActualMagneticSignScalar.signCoeff_convolution
#print axioms XuGap.ActualMagneticSignScalar.scalarSignSeries_norm_summable
#print axioms XuGap.ActualMagneticSignScalar.scalarSignSeries_sq
#print axioms XuGap.ActualMagneticSignScalar.scalarSignSeries_zero
#print axioms XuGap.ActualMagneticSignScalar.scalarSignSeries_continuousOn
#print axioms XuGap.ActualMagneticSignScalar.scalarSignSeries_pos
#print axioms XuGap.ActualMagneticSignScalar.scalarSignSeries_eq_inv_sqrt
