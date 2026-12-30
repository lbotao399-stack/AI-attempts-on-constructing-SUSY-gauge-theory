import H1Sampling.WordSeparation

/-! One diagonal geometry suffices, provided both orders and repeated
arguments are retained. The operator need not be symmetric. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace ComplexConjugate ENNReal Classical ContDiff ENat
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

section
variable {E I : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (x : I → E) (A : Module.End ℂ E) {c : ℂ}

def orderedProbe (c : ℂ) (u v : E) : E := u + c • v

theorem probe_diag (u : E) (c : ℂ) :
    ⟪orderedProbe c u u,A (orderedProbe c u u)⟫_ℂ =
    conj (1+c) * ((1+c) * ⟪u,A u⟫_ℂ) := by
  have e : orderedProbe c u u = (1+c) • u := by rw [orderedProbe,add_smul,one_smul]
  rw [e,map_smul,inner_smul_left,inner_smul_right]

theorem phase_system (hc : c^2 ≠ (conj c)^2) {a b : ℂ} (h : c*a + conj c*b = 0)
    (k : c*b + conj c*a = 0) : a = 0 := by
  apply (mul_eq_zero.mp (show (c^2 - (conj c)^2)*a = 0 from ?_)).resolve_left (sub_ne_zero.mpr hc)
  linear_combination c * h - (conj c) * k

theorem phase_recovery (hc : c^2 ≠ (conj c)^2)
    (h : ∀ i j, ⟪orderedProbe c (x i) (x j),A (orderedProbe c (x i) (x j))⟫_ℂ = 0)
    (i j : I) : ⟪x i,A (x j)⟫_ℂ = 0 := by
  have h1 : 1+c ≠ 0 := by
    intro he
    have ec : c = -1 := eq_neg_of_add_eq_zero_right he
    exact hc (by rw [ec,map_neg,map_one])
  have diag (k) : ⟪x k,A (x k)⟫_ℂ = 0 := by
    have ht := h k k
    rw [probe_diag] at ht
    have hc1 : conj (1+c) ≠ 0 := by
      intro he
      apply h1
      simpa only [starRingEnd_self_apply,map_zero] using congrArg (fun z : ℂ => conj z) he
    exact (mul_eq_zero.mp ((mul_eq_zero.mp ht).resolve_left hc1)).resolve_left h1
  have both (k l) : c*⟪x k,A (x l)⟫_ℂ + conj c*⟪x l,A (x k)⟫_ℂ = 0 := by
    have ht := h k l
    simp only [orderedProbe,map_add,map_smul,inner_add_left,inner_add_right,
      inner_smul_left,inner_smul_right,diag,mul_zero,zero_add,add_zero] at ht
    rwa [add_comm]
  exact phase_system hc (both i j) (both j i)

theorem standard_phase :
    (1+Complex.I)^2 ≠ (conj (1+Complex.I))^2 := by
  rw [map_add,map_one,Complex.conj_I]
  intro h
  have bad := congrArg Complex.im h
  norm_num [pow_two,Complex.mul_im] at bad
end

#print axioms XuGap.NativeSchwartz.orderedProbe
#print axioms XuGap.NativeSchwartz.probe_diag
#print axioms XuGap.NativeSchwartz.phase_system
#print axioms XuGap.NativeSchwartz.phase_recovery
#print axioms XuGap.NativeSchwartz.standard_phase

end XuGap.NativeSchwartz
