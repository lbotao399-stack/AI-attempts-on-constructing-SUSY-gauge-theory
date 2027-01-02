import ChargeBound
import Mathlib.Data.Nat.Choose.Cast

/-! # The physical susceptibility with its full contact subtraction -/
namespace Paper.Occupied
open MeasureTheory ConnectedCutoff YM.CF YM.CF.Fock
open scoped Matrix.Norms.L2Operator
attribute [local instance] opCStarAlgebra componentOrder
noncomputable section
variable {N : ℕ+} (cut : Lattice N)

private theorem volume_pair_count (N : ℕ+) : 2 ≤ 6*N.val^4 := by
  have h : 0 < N.val^4 := pow_pos N.pos 4
  omega

theorem susceptibility_fixed (U : GaugeField N) (h : Regular U)
    (V : GaugeField (N*2)) :
    amplitude cut U (((1/2:ℂ) • ∑ x : Lattice N,
      (latticeField x V (.bilinear true) + latticeField x V (.bilinear false)))^2) =
      Complex.ofReal (2 * (massPoly cut U).coeff 2 - 2 * (massPoly cut U).coeff 1 -
        ((6*N.val^4:ℕ):ℝ) * (massPoly cut U).coeff 0) := by
  let f : Grassmann N →ₗ[ℂ] ℂ :=
    (reading (filled (physicalQ N) (physicalJ N))
      (filled (physicalP cut U) (physicalJ N))) ∘ₗ
      (rawSource (physicalJ N) (physicalJ_skew N)).toLinearMap
  let F := form (onSpin (N:=N) chargeConj)
  let n := 6*N.val^4
  let a := (massPoly cut U).coeff
  have hn : 2 ≤ n := volume_pair_count N
  have e (j : ℕ) (hj : j ≤ n) : f (F^j) =
      Complex.ofReal ((j.factorial:ℝ) * ∑ i ∈ Finset.range (j+1),
        a i * ((n-i).choose (j-i):ℝ)) :=
    amplitude_charge_moment cut U h j hj
  have e0 : f 1 = (a 0:ℂ) := by
    simpa using e 0 (Nat.zero_le _)
  have e1 : f F = (a 0:ℂ) * n + a 1 := by
    simpa [Finset.sum_range_succ] using e 1 (by omega)
  have e2 : f (F*F) = 2 * ((a 0:ℂ) * ((n:ℂ) * (n-1)/2) +
      (a 1:ℂ) * (n-1) + a 2) := by
    have he := e 2 hn
    norm_num [Finset.sum_range_succ,Nat.cast_choose_two,Nat.cast_sub (show 1 ≤ n by omega),
      Nat.factorial_two,sq] at he
    exact he
  rw [bilinear_charge_sum]
  change f ((F - (n:ℂ) • 1)^2) = _
  rw [sq,sub_mul,mul_sub,mul_sub,smul_mul_assoc,one_mul,mul_smul_comm,mul_one,
    smul_mul_assoc,one_mul,map_sub,map_sub,map_sub,map_smul,map_smul,map_smul,
    e2,e1,e0]
  simp only [smul_eq_mul,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_natCast,
    Complex.ofReal_ofNat]
  unfold a n
  ring

variable {μ : Measure (GaugeField (N*2))} [IsFiniteMeasure μ]
variable (h : ∀ᵐ U ∂μ, Regular (fermionLinks U) ∧ ∃ k : ℤ,
  latticeIndex cut (fermionLinks U) = 4*k)
include h

theorem susceptibility_integral :
    baseMoment cut μ (fun U => ((1/2:ℂ) • ∑ x : Lattice N,
      (latticeField x U (.bilinear true) + latticeField x U (.bilinear false)))^2) =
      Complex.ofReal (2 * massCoeff cut μ 2 - ((6*N.val^4:ℕ):ℝ) * massCoeff cut μ 0) := by
  have hr := h.mono fun _ hu => hu.1
  unfold baseMoment massCoeff
  rw [← integral_const_mul,← integral_const_mul,
    ← integral_sub ((massCoeff_integrable cut hr 2).const_mul _)
      ((massCoeff_integrable cut hr 0).const_mul _),← integral_complex_ofReal]
  refine integral_congr_ae ?_
  filter_upwards [h] with U hu
  obtain ⟨hU,k,hk⟩ := hu
  rw [susceptibility_fixed cut _ hU,massPoly_odd cut _ hU hk (show Odd 1 by decide),
    mul_zero,sub_zero]

theorem susceptibility_normalized (h0 : 0 < massPartition cut μ 0) :
    baseMoment cut μ (fun U => ((1/2:ℂ) • ∑ x : Lattice N,
      (latticeField x U (.bilinear true) + latticeField x U (.bilinear false)))^2) /
        baseMoment cut μ (fun _ => 1) =
      sigmaMoment cut μ 2 - ((6*N.val^4:ℕ):ℂ) := by
  have hr := h.mono fun _ hu => hu.1
  rw [susceptibility_integral cut h,base_vacuum cut hr,
    sigmaMoment_eq cut hr 2 (volume_pair_count N),← mass_partition_zero cut hr,
    Nat.factorial_two,Complex.ofReal_sub,Complex.ofReal_div,Complex.ofReal_mul,
    Complex.ofReal_mul,Complex.ofReal_mul]
  have hp := Complex.ofReal_ne_zero.mpr h0.ne'
  push_cast
  field_simp

end
end Paper.Occupied
