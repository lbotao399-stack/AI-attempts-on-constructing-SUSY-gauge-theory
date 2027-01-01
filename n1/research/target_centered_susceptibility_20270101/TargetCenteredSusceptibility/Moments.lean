import TargetCenteredSusceptibility.Homogeneous

/-! The first two additive moments at fixed gauge field. -/

namespace TargetCenteredSusceptibility
namespace DoubledMassNativeReparam
open Paper Matrix MeasureTheory Polynomial
open DoubledMassTarget DoubledMassNativeJets DoubledMassNativePhase
open scoped BigOperators Matrix.Norms.L2Operator
noncomputable section
variable {N : ℕ+}

theorem reparam_coeff (d : ℕ) (P : ℂ[X]) (r : ℕ) (hr : r ≤ d) :
    (reparam d P).coeff r =
      ∑ j ∈ Finset.range (r+1), P.coeff j * (((d-j).choose (r-j):ℕ):ℂ) := by
  rw [reparam,finsetSum_coeff]
  have e : (∑ j ∈ Finset.range (r+1), (C (P.coeff j)*X^j*(1+X)^(d-j)).coeff r) =
      ∑ j ∈ Finset.range (d+1), (C (P.coeff j)*X^j*(1+X)^(d-j)).coeff r := by
    apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hr))
    intro j _ hj
    rw [mul_assoc,coeff_C_mul,coeff_X_pow_mul']
    simp only [Finset.mem_range,not_lt] at hj
    rw [if_neg (by omega),mul_zero]
  rw [← e]
  apply Finset.sum_congr rfl
  intro j hj
  have h : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [mul_assoc,coeff_C_mul,coeff_X_pow_mul',if_pos h,coeff_one_add_X_pow]

theorem rawPoint_first (cut : Lattice N) (U : GaugeField N)
    (h : Regular U) (k : ℤ) (hidx : latticeIndex cut U=4*k) :
    (rawPoint cut U).coeff 1 =
      (pfDegree N:ℂ)*(centeredPoint cut U).coeff 0 := by
  rw [rawPoint_reparam cut U h,reparam_coeff _ _ 1 (le_trans (by decide : 1≤2) (degree_two N))]
  simp [Finset.sum_range_succ,centeredPoint_first_zero cut U h k hidx,mul_comm]

theorem rawPoint_second (cut : Lattice N) (U : GaugeField N)
    (h : Regular U) (k : ℤ) (hidx : latticeIndex cut U=4*k) :
    (rawPoint cut U).coeff 2 =
      ((pfDegree N).choose 2:ℂ)*(centeredPoint cut U).coeff 0 +
      (centeredPoint cut U).coeff 2 := by
  rw [rawPoint_reparam cut U h,reparam_coeff _ _ 2 (degree_two N)]
  simp [Finset.sum_range_succ,centeredPoint_first_zero cut U h k hidx,mul_comm]

/-- The unnormalized moments before gauge averaging, at the prescribed index. -/
theorem point_raw_moments (cut : Lattice N) (U : GaugeField N)
    (h : Regular U) (k : ℤ) (hidx : latticeIndex cut U=4*k) :
    berezin (gaussian (onSpin chargeConj*overlap cut U)*bareAddMark N) =
      (pfDegree N:ℂ)*berezin (gaussian (onSpin chargeConj*overlap cut U)) ∧
    berezin (gaussian (onSpin chargeConj*overlap cut U)*
      ((1/2:ℂ) • (bareAddMark N)^2)) =
      ((pfDegree N).choose 2:ℂ)*berezin (gaussian (onSpin chargeConj*overlap cut U))+
      berezin (gaussian (onSpin chargeConj*overlap cut U)*
        ((1/2:ℂ) • (quad (onSpin chargeConj*(1-overlap cut U)))^2)) := by
  have a := rawPoint_first cut U h k hidx
  have b := rawPoint_second cut U h k hidx
  have hc := component_card_two N
  unfold rawPoint centeredPoint at a b
  rw [point_coeff _ _ 1 (le_trans (by decide : 1≤2) hc),point_coeff _ _ 0 (Nat.zero_le _),raw_mark_eq] at a
  rw [point_coeff _ _ 2 hc,point_coeff _ _ 0 (Nat.zero_le _),point_coeff _ _ 2 hc,raw_mark_eq] at b
  constructor
  · simpa using a
  · simp only [mul_smul_comm,map_smul,smul_eq_mul]
    norm_num at b
    linear_combination b

end
end DoubledMassNativeReparam
end TargetCenteredSusceptibility

#print axioms TargetCenteredSusceptibility.DoubledMassNativeReparam.reparam_coeff
#print axioms TargetCenteredSusceptibility.DoubledMassNativeReparam.rawPoint_first
#print axioms TargetCenteredSusceptibility.DoubledMassNativeReparam.rawPoint_second
#print axioms TargetCenteredSusceptibility.DoubledMassNativeReparam.point_raw_moments
