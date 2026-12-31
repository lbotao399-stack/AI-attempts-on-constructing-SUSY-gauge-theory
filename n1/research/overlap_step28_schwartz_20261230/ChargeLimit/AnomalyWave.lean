import ChargeLimit.AnomalyLink

/-! Conservation of the pure gamma-trace column puts the upper
bilinear vacuum vector on the massless wave equation. -/
noncomputable section
open Paper Filter Matrix
open scoped SchwartzMap Topology InnerProductSpace
namespace ChargeLimit.Anomaly
open Physical
variable {R : QuantumTheory} {f g : Test} {α β : Fin 2} {μ ν : Fin 4}
open Born (upper)

lemma mixed_test (W : SectorBase R) (A : Supersymmetry R) (h : conserved R 0 1)
    (u : R.domain) (α : Fin 2) (hg : HasCompactSupport (⇑g)) :
    ∑ μ, ∑ β, bar μ α β * (2 * ∑ ν, sigma ν β α * (Complex.I *
      ⟪(u:R.H),(upper (kinBase W) (partialTest (partialTest g μ) ν):R.H)⟫_ℂ)) = 0 := by
  have he := congrArg (fun v : R.H => ⟪A.Q α u,v⟫_ℂ) (contracted W A h α g)
  simp only [inner_sum,inner_smul_right,inner_zero_right] at he
  rw [← he]
  exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun β _ =>
    congrArg (bar μ α β * ·) (crossed W A α β u (partial_compact hg μ)).symm

lemma wave_test (W : SectorBase R) (A : Supersymmetry R) (h : conserved R 0 1)
    (u : R.domain) (hg : HasCompactSupport (⇑g)) :
    ∑ μ, (metric μ:ℂ) *
      ⟪(u:R.H),(upper (kinBase W) (partialTest (partialTest g μ) μ):R.H)⟫_ℂ = 0 := by
  have he := Finset.sum_eq_zero (s:=Finset.univ) (fun α _ => mixed_test W A h u α hg)
  rw [Finset.sum_comm] at he
  apply mul_left_cancel₀ (show 4 * Complex.I ≠ 0 from mul_ne_zero (by norm_num) Complex.I_ne_zero)
  rw [mul_zero,← he,Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [sum_trace μ (fun ν => Complex.I *
      ⟪(u:R.H),(upper (kinBase W) (partialTest (partialTest g μ) ν):R.H)⟫_ℂ)]
  ring

theorem massless (W : SectorBase R) (A : Supersymmetry R) (h : conserved R 0 1)
    (hg : HasCompactSupport (⇑g)) :
    ∑ μ, metric μ • (upper (kinBase W) (partialTest (partialTest g μ) μ):R.H) = 0 := by
  apply (domain_dense W).eq_of_inner_right ℂ
  intro u hu
  simp only [inner_sum,inner_zero_right,← Complex.coe_smul,inner_smul_right]
  exact wave_test W A h ⟨u,hu⟩ hg

end ChargeLimit.Anomaly
