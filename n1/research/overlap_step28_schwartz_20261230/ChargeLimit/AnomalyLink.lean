import ChargeLimit.AnomalyTrace

/-! Use the exact transformation and mixed anticommutator on
the original domain. Only the bilinear vector is differentiated. -/
noncomputable section
open Paper Filter Matrix
open scoped SchwartzMap Topology InnerProductSpace
namespace ChargeLimit.Anomaly
open Physical
variable {R : QuantumTheory} {f g : Test} {α β : Fin 2} {μ ν : Fin 4}
open Born (upper response charge_upper adjoint_upper)

lemma contracted (W : SectorBase R) (A : Supersymmetry R) (h : conserved R 0 1)
    (α : Fin 2) (g : Test) :
    ∑ μ, ∑ β, bar μ α β • A.Q β (upper (kinBase W) (partialTest g μ)) = 0 := by
  have he := congrArg (fun M : Op R => (M (vacuum (kinBase W)):R.H))
    (h (Fin.natAdd 2 α) g _ (partial_eq g))
  simp only [second,LinearMap.sum_apply,LinearMap.smul_apply,Submodule.coe_sum,
    Submodule.coe_smul,LinearMap.zero_apply,Submodule.coe_zero] at he
  rw [← smul_zero A.w]
  simp only [charge_upper W]
  rw [← he,Finset.smul_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun β _ => smul_comm ..

lemma crossed (W : SectorBase R) (A : Supersymmetry R) (α β : Fin 2)
    (u : R.domain) (hg : HasCompactSupport (⇑g)) :
    ⟪A.Q α u,A.Q β (upper (kinBase W) g)⟫_ℂ =
      2 * ∑ ν, sigma ν β α * (Complex.I *
        ⟪(u:R.H),(upper (kinBase W) (partialTest g ν):R.H)⟫_ℂ) := by
  have he := A.algebra β α u (upper (kinBase W) g)
  rw [adjoint_upper W,inner_zero_right,zero_add] at he
  rw [he]
  congr 1
  refine Finset.sum_congr rfl fun ν _ => ?_
  have hd := drift_component W (.bilinear true) hg u (vacuum (kinBase W)) ν
  rw [momentum_symmetric W] at hd
  rw [momentum_symmetric W ν _ (vacuum (kinBase W))] at hd
  simp only [show R.momentum ν (vacuum (kinBase W)) = 0 from momentum_vacuum (kinBase W) ν,
    inner_zero_right,sub_zero] at hd
  exact congrArg (sigma ν β α * ·) hd

end ChargeLimit.Anomaly
