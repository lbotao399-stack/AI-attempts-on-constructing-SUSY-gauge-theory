import SelectedSector.PositiveSeries

/-! An affine minorant under the law weighted by a power of the
deficit. The undivided version is valid even for zero moments. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

open LatticeGap LatticeDag.Energy ActualFiniteSU2OverlapU01 Recon.Partition
open ActualU1GaugeAdmissionU01 ActualU1GaugeContinuityU01

variable {n : ℕ} {x a : ℝ}

theorem weighted_tangent (t : ℝ) (k : ℕ) (ha : 0 < a) (hx : 0 ≤ x) :
    Real.exp (t*a) * (x^k + (t-k/a) * (x^(k+1)-a*x^k)) ≤
      a^k * Real.exp (t*x) := by
  have h : x/a ≤ Real.exp (x/a-1) := by
    simpa only [sub_add_cancel] using Real.add_one_le_exp (x/a-1)
  have b := pow_le_pow_left₀ (div_nonneg hx ha.le) h k
  rw [div_pow,←Real.exp_nat_mul] at b
  have d := (div_le_iff₀ (pow_pos ha k)).mp b
  have hp := Real.add_one_le_exp ((t-k/a)*(x-a))
  calc
    _ = Real.exp (t*a) * (x^k * ((t-k/a)*(x-a)+1)) := by ring
    _ ≤ Real.exp (t*a) * (x^k * Real.exp ((t-k/a)*(x-a))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp (pow_nonneg hx k))
        (Real.exp_pos _).le
    _ ≤ Real.exp (t*a) *
        (Real.exp (k*(x/a-1)) * a^k * Real.exp ((t-k/a)*(x-a))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right d (Real.exp_pos _).le)
        (Real.exp_pos _).le
    _ = a^k * Real.exp (t*x) := by
      rw [←mul_assoc,←mul_assoc,←Real.exp_add,mul_comm _ (a^k),mul_assoc,←Real.exp_add]
      congr 2
      field_simp
      ring

theorem PlaquetteLaw.two_moment (p : PlaquetteLaw n) (t : ℝ) (k : ℕ) (ha : 0 < a) :
    Real.exp (t*a) * (p.moment k + (t-k/a) * (p.moment (k+1) - a*p.moment k)) ≤
      a^k * p.realTilt t := by
  have c (i : ℕ) := p.integral (fun x => x^i) (by fun_prop)
  have d : Integrable (fun U => (t-k/a)*(p.X U^(k+1)*p.w U - a*(p.X U^k*p.w U)))
      (linkMeasure n) := ((c (k+1)).sub ((c k).const_mul a)).const_mul _
  have b := p.integral (fun x => Real.exp (t*x)) (by fun_prop)
  unfold moment realTilt
  rw [←integral_const_mul a,←integral_sub (c (k+1)) ((c k).const_mul _),
    ←integral_const_mul (t-k/a),←integral_add (c k) d,←integral_const_mul,←integral_const_mul]
  refine integral_mono (((c k).add d).const_mul _) (b.const_mul _) fun U => ?_
  dsimp only [Pi.add_apply,Pi.sub_apply]
  by_cases h : p.w U = 0
  · simp [h]
  · have e := mul_le_mul_of_nonneg_right (weighted_tangent t k ha (p.range U h).1)
      (p.positive U)
    convert e using 1 <;> ring

theorem PlaquetteLaw.calibrated_lower (p : PlaquetteLaw n) (t : ℝ) (k : ℕ)
    (ha : 0 < a) (match' : p.moment (k+1) = a*p.moment k) :
    Real.exp (t*a) * p.moment k ≤ a^k * p.realTilt t := by
  simpa only [match',sub_self,mul_zero,add_zero] using p.two_moment t k ha

#print axioms XuGap.SelectedSector.weighted_tangent
#print axioms XuGap.SelectedSector.PlaquetteLaw.two_moment
#print axioms XuGap.SelectedSector.PlaquetteLaw.calibrated_lower
end XuGap.SelectedSector
