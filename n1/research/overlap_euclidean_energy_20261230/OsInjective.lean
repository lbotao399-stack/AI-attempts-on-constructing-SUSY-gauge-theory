import OsRealClaim

/-!
# Self-adjointness and continuity at zero give injectivity by iterated halving
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate NNReal
open GoT
namespace OsReflection
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {P : ℝ≥0 → H →L[ℂ] H}

theorem heat_self (h : Heat P) (s) : IsSelfAdjoint (P s) := h.adjoint s

theorem half_null (h : Heat P) {s : ℝ≥0} {z : H} (e : P s z = 0) :
    P (s * (1/2)) z = 0 := by
  let a : ℝ≥0 := s * (1/2)
  have v : a+a=s := by
    apply NNReal.eq
    simp only [a,NNReal.coe_add,NNReal.coe_div,NNReal.coe_mul,NNReal.coe_one,NNReal.coe_ofNat]
    ring
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  change ⟪P a z,P a z⟫_ℂ = 0
  rw [← ContinuousLinearMap.adjoint_inner_right,h.adjoint]
  change ⟪z,(P a * P a) z⟫_ℂ = 0
  rw [← h.add,v,e,inner_zero_right]

theorem heat_injective (h : Heat P) : Function.Injective (P 1) := by
  have ker (z : H) (e : P 1 z = 0) : z = 0 := by
    have v (n : ℕ) : P ((1/2)^n) z = 0 := by
      induction n with
      | zero => rwa [pow_zero]
      | succ n i => rw [pow_succ];exact half_null h i
    have y : Tendsto (fun n : ℕ => ((1/2:ℝ≥0)^n)) atTop (𝓝 0) :=
      NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by apply NNReal.coe_lt_coe.mp;norm_num : (1/2 : ℝ≥0) < 1)
    have t := ((h.strong z).tendsto 0).comp y
    simp only [Function.comp_def,v,h.zero,ContinuousLinearMap.one_apply] at t
    exact tendsto_nhds_unique t tendsto_const_nhds
  intro u v e
  exact sub_eq_zero.mp (ker _ (by rw [map_sub,e,sub_self]))

#print axioms OsReflection.heat_self
#print axioms OsReflection.half_null
#print axioms OsReflection.heat_injective
end OsReflection
