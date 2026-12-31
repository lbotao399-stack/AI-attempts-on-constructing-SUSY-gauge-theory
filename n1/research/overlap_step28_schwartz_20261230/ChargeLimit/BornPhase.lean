import ChargeLimit.BornCharges
import ChargeLimit.WickEnergy

/-! Two parallel nontrivial supercurrents in the *same* Wightman
sector differ by a phase. Weak charge limits and the mixed algebra
suffice, without essential self-adjointness hypotheses. -/
noncomputable section
open Paper Filter
open scoped SchwartzMap Topology InnerProductSpace
namespace ChargeLimit.Born
open Ordered Physical LatticeWard
variable {R : QuantumTheory} {q : 𝓢(Points 2,ℂ)} {z y t : ℂ}
variable {A B : Supersymmetry R}

theorem charge_scale (W : IsWightman R) (hz : B.z = t * A.z) (hy : B.y = t * A.y)
    (α : Fin 2) (v : R.domain) : B.Q α v = t • A.Q α v := by
  apply (domain_dense (base W)).eq_of_inner_right ℂ
  intro u hu
  let ψ : R.domain := ⟨u,hu⟩
  have hb := B.charge α standard standard.property ψ v
  have ha := (A.charge α standard standard.property ψ v).const_mul t
  rw [inner_smul_right]
  simp only [hz,hy,current_scale,LinearMap.smul_apply,Submodule.coe_smul,inner_smul_right] at hb
  exact tendsto_nhds_unique hb ha

theorem adjoint_scale (W : IsWightman R) (hz : B.z = t * A.z) (hy : B.y = t * A.y)
    (α : Fin 2) (v : R.domain) : B.Qstar α v = star t • A.Qstar α v := by
  apply (domain_dense (base W)).eq_of_inner_left ℂ
  intro u hu
  let ψ : R.domain := ⟨u,hu⟩
  change ⟪B.Qstar α v,(ψ:R.H)⟫_ℂ = ⟪star t • A.Qstar α v,(ψ:R.H)⟫_ℂ
  rw [inner_smul_left,B.adjoint,A.adjoint,charge_scale W hz hy,inner_smul_right,
    starRingEnd_apply,star_star]

theorem unimodular (W : IsWightman R) (hi : Physical.Connected (kin W))
    (hz : B.z = t * A.z) (hy : B.y = t * A.y) : ‖t‖ = 1 := by
  obtain ⟨α,hα⟩ := Wick.active_energy W A hi
  let v := Wick.cell A α (vacuum (kin W))
  have he : Wick.activated B v = ‖t‖^2 * Wick.activated A v := by
    simp only [Wick.activated,charge_scale W hz hy,adjoint_scale W hz hy,norm_smul,
      norm_star,mul_pow,Finset.mul_sum,mul_add]
  have hu : Wick.activated B v = Wick.activated A v :=
    (Paper.test_energy R B v).trans (Paper.test_energy R A v).symm
  rw [hu] at he
  have h1 : ‖t‖^2 = 1 := mul_right_cancel₀ (ne_of_gt hα) (he.symm.trans (one_mul _).symm)
  nlinarith [norm_nonneg t]

end ChargeLimit.Born
