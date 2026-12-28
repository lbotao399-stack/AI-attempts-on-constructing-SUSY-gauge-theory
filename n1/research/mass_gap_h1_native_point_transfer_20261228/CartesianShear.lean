import D4Bridge.ShearVectors

/-! Pass from two real polynomial axes to a single field-valued expansion in the complex coordinate. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped ComplexConjugate Classical
variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem series_real {f : ℂ → V} (h : f ∈ shearSeries V) :
    (fun z : ℂ => (z.re : ℂ) • f z) ∈ shearSeries V := by
  have r := (shearSeries V).smul_mem ((2:ℂ)⁻¹)
    ((shearSeries V).add_mem (series_shift h 1 0) (series_shift h 0 1))
  simpa only [Complex.re_eq_add_conj,div_eq_inv_mul,smul_eq_mul,pow_zero,pow_one,mul_one,one_mul,
    Pi.add_def,Pi.smul_def,add_smul,mul_smul] using r

theorem series_imag {f : ℂ → V} (h : f ∈ shearSeries V) :
    (fun z : ℂ => (z.im : ℂ) • f z) ∈ shearSeries V := by
  have r := (shearSeries V).smul_mem ((2*Complex.I)⁻¹)
    ((shearSeries V).sub_mem (series_shift h 1 0) (series_shift h 0 1))
  simpa only [Complex.im_eq_sub_conj,div_eq_inv_mul,smul_eq_mul,pow_zero,pow_one,mul_one,one_mul,
    Pi.sub_def,Pi.smul_def,sub_smul,mul_smul] using r

theorem cartesian_term (v : V) (p q : ℕ) :
    (fun z : ℂ => (z.re : ℂ)^p • (z.im : ℂ)^q • v) ∈ shearSeries V := by
  induction p with
  | succ p hp => simpa only [pow_succ',mul_smul] using series_real hp
  | zero =>
    simp only [pow_zero,one_smul]
    induction q with
    | zero => simpa only [pow_zero,one_smul] using series_constant v
    | succ q hq => simpa only [pow_succ',mul_smul] using series_imag hq

theorem cartesian_sum {n m : ℕ} (v : Fin n → Fin m → V) :
    (fun z : ℂ => ∑ i, ∑ j, (z.re : ℂ)^i.val • (z.im : ℂ)^j.val • v i j) ∈
      shearSeries V := by
  have h := (shearSeries V).sum_mem (t := Finset.univ) fun i _ =>
    (shearSeries V).sum_mem (t := Finset.univ) fun j _ => cartesian_term (v i j) i.val j.val
  convert h using 1
  funext z
  simp only [Finset.sum_apply]

#print axioms XuGap.NativeSchwartz.series_real
#print axioms XuGap.NativeSchwartz.series_imag
#print axioms XuGap.NativeSchwartz.cartesian_term
#print axioms XuGap.NativeSchwartz.cartesian_sum
end XuGap.NativeSchwartz
