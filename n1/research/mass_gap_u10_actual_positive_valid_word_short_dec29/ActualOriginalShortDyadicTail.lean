import XuGap.ActualOriginalShortCoordinateGeom
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
namespace XuGap
open scoped BigOperators
/-- Shell order d=4+μ. Choose N=d+1 integrations by parts, so the
outer annuli carry the scalar factor 2^j / R^(d+1).
No logarithmic depth loss in the Fourier tail. -/
theorem actualShortDyadicOuter (R:ℝ) (hR:0<R) (n d:Nat)
    (hcut:(2:ℝ)^n≤R):
    ∑ j∈Finset.range n,(2:ℝ)^j / R^(d+1)≤1/R^d:=by
  have hgeom:∀ n:Nat,∑ j∈Finset.range n,(2:ℝ)^j≤(2:ℝ)^n:=by
    intro n
    induction n with
    | zero=>norm_num
    | succ n ih=>
      rw [Finset.sum_range_succ,pow_succ]
      linarith
  simp_rw [div_eq_mul_inv]
  rw [←Finset.sum_mul]
  calc
    _≤R*(R^(d+1))⁻¹:=mul_le_mul_of_nonneg_right ((hgeom n).trans hcut) (inv_nonneg.mpr (pow_nonneg hR.le _))
    _=1*(R^d)⁻¹:=by rw [pow_succ];field_simp;ring
/-- Inner annuli with rho_j≤1/R, before taking any infinite limit;
each finite truncation has the same upper bound. -/
theorem actualShortDyadicInner (R:ℝ) (hR:0<R) (n d k:Nat)
    (hd:0<d) (hcut:R≤2*(2:ℝ)^n):
    ∑ j∈Finset.range k,1/(2:ℝ)^((n+j)*d)≤
       4*(2:ℝ)^d/R^d:=by
  have hgeom:(1/(2:ℝ)^d)≤3/4:=by
    have hd2:(2:ℝ)≤(2:ℝ)^d:=by
      calc
        (2:ℝ)=(2:ℝ)^1:=by norm_num
        _≤(2:ℝ)^d:=pow_le_pow_right₀ (by norm_num : 1≤(2:ℝ)) (Nat.succ_le_of_lt hd)
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  have he:∑ j∈Finset.range k,1/(2:ℝ)^((n+j)*d)=
      (1/(2:ℝ)^(n*d))*(∑ j∈Finset.range k,(1/(2:ℝ)^d)^j):=by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [Nat.add_mul,pow_add,div_pow,one_pow,←pow_mul,Nat.mul_comm d j]
    field_simp
  rw [he]
  have hh:=mul_le_mul_of_nonneg_left (actualShortCoordinateGeom (1/(2:ℝ)^d) (by positivity) hgeom k) (by positivity : 0≤1/(2:ℝ)^(n*d))
  refine hh.trans ?_
  rw [mul_comm,pow_mul]
  have hp:R^d≤(2*(2:ℝ)^n)^d:=pow_le_pow_left₀ hR.le hcut _
  rw [mul_pow] at hp
  apply (le_div_iff₀ (pow_pos hR d)).mpr
  calc
    _≤(4*(1/((2:ℝ)^n)^d))*((2:ℝ)^d*((2:ℝ)^n)^d):=
      mul_le_mul_of_nonneg_left hp (by positivity)
    _=4*(2:ℝ)^d:=by field_simp;ring
#print axioms actualShortDyadicOuter
#print axioms actualShortDyadicInner
end XuGap
