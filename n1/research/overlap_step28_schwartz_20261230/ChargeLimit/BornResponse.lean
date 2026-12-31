import ChargeLimit.BornBilinear

/-! A compact profile for which the field response is nonzero, and
an identity expressing its normalized square by differentiated
two-point data. All constants use the physical translation convention. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped SchwartzMap Topology InnerProductSpace
namespace ChargeLimit.Born
open Ordered Physical FromTarget
variable {R : QuantumTheory} {f : Test} {α : Fin 2} {n : ℕ}
variable {z y w u v t : ℂ}

lemma energy_identity (W : SectorBase R) (A : Supersymmetry R) (α : Fin 2)
    (hf : HasCompactSupport (⇑f)) :
    ⟪(upper (kinBase W) f:R.H),(driftField R (mixedWeight α α) (.bilinear true) f
      (vacuum (kinBase W)):R.H)⟫_ℂ =
      ((‖A.w‖:ℂ)^2) * ⟪(response (kinBase W) α f:R.H),(response (kinBase W) α f:R.H)⟫_ℂ := by
  rw [← field_drift W _ _ hf,drift_vacuum W,momentumForm_mixed W,← A.algebra]
  change ⟪A.Qstar α (upper _ f),A.Qstar α (upper _ f)⟫_ℂ +
    ⟪A.Q α (upper _ f),A.Q α (upper _ f)⟫_ℂ = _
  rw [adjoint_upper W,inner_zero_left,zero_add,charge_upper W,inner_smul_left,
    inner_smul_right,← mul_assoc,mul_comm _ A.w,Complex.mul_conj,Complex.normSq_eq_norm_sq,
    Complex.ofReal_pow]

theorem response_nonzero (W : IsWightman R) (hi : Physical.Connected (kin W))
    (A : Supersymmetry R) :
    ∃ (α : Fin 2) (f : Test), HasCompactSupport (⇑f) ∧ response (kin W) α f ≠ 0 := by
  obtain ⟨f,hf,hn⟩ := hi.witness W
  by_contra! he
  apply hn
  apply vacuum_of_charges_zero W A
  · intro α
    change A.Q α (upper _ f) = _
    rw [charge_upper (base W)]
    change A.w • (response (kin W) α f:R.H) = 0
    rw [he α f hf,Submodule.coe_zero,smul_zero]
  exact fun α => adjoint_upper (base W) A α f

theorem response_countable (W : IsWightman R) (hi : Physical.Connected (kin W))
    (A : Supersymmetry R) (B : TestFamily) :
    ∃ (α : Fin 2) (n : ℕ) (f : ↥(B.atRadius n)), response (kin W) α f ≠ 0 := by
  obtain ⟨α,g,hg,hn⟩ := response_nonzero W hi A
  obtain ⟨n,hs⟩ := supported.exists hg
  by_contra! he
  let u := response (kin W) α g
  have hh : variation R 1 α true g u (vacuum (kin W)) = 0 := by
    refine closure_minimal ?_
      (isClosed_eq (continuous_variation W 1 α true u (vacuum (kin W))) continuous_const)
      (B.dense n hs)
    intro f hf
    change variation _ _ _ _ _ _ _ = 0
    rw [← varied_inner]
    change ⟪(u:R.H),(response (kin W) α f:R.H)⟫_ℂ = 0
    rw [show response (kin W) α f = 0 from he α n ⟨f,hf⟩,Submodule.coe_zero,inner_zero_right]
  rw [← varied_inner] at hh
  exact hn (Subtype.ext ((inner_self_eq_zero (𝕜:=ℂ)).mp hh))

end ChargeLimit.Born
