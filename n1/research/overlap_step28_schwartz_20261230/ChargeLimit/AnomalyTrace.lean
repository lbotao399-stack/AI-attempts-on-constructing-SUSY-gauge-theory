import ChargeLimit.AnomalyWeyl

/-! Trace the Weyl operator against the Pauli matrices in the
target algebra. In particular the time derivative has positive sign. -/
noncomputable section
open Paper Filter Matrix
open scoped SchwartzMap Topology InnerProductSpace
namespace ChargeLimit.Anomaly
open Physical
variable {R : QuantumTheory} {f g : Test} {α β : Fin 2} {μ ν : Fin 4}

lemma trace (μ ν : Fin 4) :
    ∑ α, ∑ β, bar μ α β * sigma ν β α =
      if μ = ν then 2 * (metric μ:ℂ) else 0 := by
  simp only [bar,mul_assoc,← Finset.mul_sum]
  have he : (∑ α, ∑ β, sigma μ α β * sigma ν β α) = Matrix.trace (sigma μ * sigma ν) := by
    simp only [Matrix.trace,diag_apply,Matrix.mul_apply]
  rw [he,Frames.trace_sigma]
  split <;> ring

lemma sum_trace (μ : Fin 4) (h : Fin 4 → ℂ) :
    ∑ α, ∑ β, bar μ α β * (2 * ∑ ν, sigma ν β α * h ν) =
      4 * (metric μ:ℂ) * h μ := by
  simp only [Finset.mul_sum]
  conv_lhs =>
    arg 2; ext α; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  calc
    _ = ∑ ν, 2 * (∑ α, ∑ β, bar μ α β * sigma ν β α) * h ν := by
      simp only [Finset.mul_sum,Finset.sum_mul]
      refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => ?_
      ring
    _ = _ := by
      simp_rw [Anomaly.trace]
      simp only [mul_ite,ite_mul,mul_zero,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true]
      ring

end ChargeLimit.Anomaly
