import GapFromTarget.Dictionary.Data

/-!
# The clauses that the target records
-/

noncomputable section
open Complex MeasureTheory Filter Matrix GoT GoT.Theory
open Paper (Space Field IsChargeSequence)
open TargetReconstruction (Ops Wightman Regular ChargeLaws TargetLabels unit current)
open LatticeGap LatticeDag.Action
open scoped Topology InnerProductSpace SchwartzMap ContDiff ComplexConjugate

namespace GapFromTarget.Dictionary.Sector

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {d : Fin 4 → V →ₗ[ℂ] V} {δ δstar : Fin 2 → V →ₗ[ℂ] V} {F : TargetReconstruction.Theory V}
  (S : Sector o d δ δstar F) (j : (Field → ℂ) →ₗ[ℂ] V) (N : Names V)

private theorem lorentz_point (p x : E4) :
    Paper.lorentzForm (point p) (point x) =
      x 0 * p 0 - ∑ k : Fin 3, x k.succ * p k.succ := by
  simp [Paper.lorentzForm, Paper.metric, point, Fin.sum_univ_four, Fin.sum_univ_three]
  ring

private theorem spectrum_rep (hF : Wightman o F) : (rep hF).SpectrumIn forwardCone := by
  intro f hf v
  have hz : ∀ p : Space, 0 ≤ p 3 → 0 ≤ Paper.lorentzForm p p →
      ∫ a : Space, cexp (I * Paper.lorentzForm p a) * pull f a = 0 := by
    intro p hp hpp
    obtain ⟨q, rfl⟩ := pt.surjective p
    rw [pt_apply, lorentz_point] at hpp
    have hq : q ∈ forwardCone := by
      refine ⟨hp, ?_⟩
      simpa only [spaceSq, pow_two] using sub_nonneg.mp hpp
    have hzero : PoincareRep.symbol f q = 0 :=
      image_eq_zero_of_notMem_tsupport fun h => Set.disjoint_left.mp hf h hq
    rw [← pt.measurePreserving.integral_comp pt.toHomeomorph.measurableEmbedding]
    simp only [pt_apply, pull_apply, lorentz_point]
    simpa only [PoincareRep.symbol, mul_comm (f _)] using hzero
  have h := hF.spectrum (pull f) hz v
  rw [← pt.measurePreserving.integral_comp pt.toHomeomorph.measurableEmbedding] at h
  simp only [pt_apply, pull_apply] at h
  exact h

private theorem adjoint_star (α : Fin 2) (ψ χ : F.domain) :
    ⟪(ψ : F.H), (S.Qstar α χ : F.H)⟫_ℂ = ⟪(S.Q α ψ : F.H), (χ : F.H)⟫_ℂ := by
  rw [← inner_conj_symm, S.charges.adjoint, inner_conj_symm]

private theorem pauli_index (μ : Fin 4) : GoT.pauli μ = Paper.sigma (index μ) := by
  fin_cases μ <;> rfl

private theorem sum_index (f : Fin 4 → ℂ) : ∑ μ, f μ = ∑ μ, f (index μ) := by
  simp only [Fin.sum_univ_four]
  change f 0 + f 1 + f 2 + f 3 = f 3 + f 0 + f 1 + f 2
  ring

private theorem charge_mixed_rep (α β : Fin 2) :
    S.move (S.Q α) * (-S.move (S.Qstar β)) + (-S.move (S.Qstar β)) * S.move (S.Q α) =
      -(2 : ℂ) • ∑ μ, GoT.pauli μ α β • (rep S.wightman).P μ := by
  refine LinearMap.ext fun v => ext_inner_left ℂ fun w => ?_
  obtain ⟨χ, rfl⟩ := S.e.surjective v
  obtain ⟨ψ, rfl⟩ := S.e.surjective w
  simp only [LinearMap.add_apply, Module.End.mul_apply, LinearMap.neg_apply, map_neg,
    LinearMap.smul_apply, LinearMap.sum_apply, inner_add_right, inner_neg_right,
    inner_smul_right, inner_sum, neg_mul, ← neg_add]
  change -(⟪(ψ : F.H), (S.Q α (S.Qstar β χ) : F.H)⟫_ℂ +
      ⟪(ψ : F.H), (S.Qstar β (S.Q α χ) : F.H)⟫_ℂ) =
    -(2 * ∑ μ, GoT.pauli μ α β * ⟪(ψ : F.H), ((rep S.wightman).P μ (S.e χ) : F.H)⟫_ℂ)
  rw [← S.charges.adjoint α ψ, S.adjoint_star β ψ, S.charges.algebra]
  simp only [e, momentum, pauli_index]
  rw [sum_index (fun μ => Paper.sigma μ α β * ⟪(ψ : F.H), F.momentum μ χ⟫_ℂ)]

theorem target : GapFromTarget.Target (S.theory j N) := by
  refine ⟨spectrum_rep S.wightman, S.wightman.vacuum_unit,
    fun x => S.wightman.vacuum_invariant (point x) 1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv
    obtain ⟨z, hz⟩ := S.unique v (fun a => by
      obtain ⟨x, rfl⟩ := pt.surjective a
      exact hv x)
    exact Submodule.mem_span_singleton.mpr ⟨z, hz.symm⟩
  · change (0 : ℝ) < 2
    norm_num
  · intro α v w
    obtain ⟨χ, rfl⟩ := S.e.surjective v
    obtain ⟨ψ, rfl⟩ := S.e.surjective w
    change ⟪(ψ : F.H), -(S.Qstar α χ : F.H)⟫_ℂ = -⟪(S.Q α ψ : F.H), (χ : F.H)⟫_ℂ
    rw [inner_neg_right, S.adjoint_star]
  · intro α
    let Ω : F.domain := ⟨F.vacuum, S.wightman.vacuum_mem⟩
    obtain ⟨h, h'⟩ := S.vacuum α Ω rfl
    change S.e (S.Q α Ω) = 0 ∧ -S.e (S.Qstar α Ω) = 0
    rw [h, h', map_zero, neg_zero]
    exact ⟨rfl, rfl⟩
  · intro α β
    refine LinearMap.ext fun v => ext_inner_left ℂ fun w => ?_
    obtain ⟨χ, rfl⟩ := S.e.surjective v
    obtain ⟨ψ, rfl⟩ := S.e.surjective w
    change ⟪(ψ : F.H), (S.Q α (S.Q β χ) : F.H) + (S.Q β (S.Q α χ) : F.H)⟫_ℂ =
      ⟪(ψ : F.H), (0 : F.H)⟫_ℂ
    rw [inner_add_right, inner_zero_right, ← S.charges.adjoint α ψ, ← S.charges.adjoint β ψ]
    exact S.charges.algebra_zero α β ψ χ
  · intro α β
    change _ = -((2 : ℝ) : ℂ) • ∑ μ, GoT.pauli μ α β • (rep S.wightman).P μ
    rw [Complex.ofReal_ofNat]
    exact S.charge_mixed_rep α β
  · intro A α v
    obtain ⟨ψ, rfl⟩ := S.e.surjective v
    exact S.charges.covariant 0 A α ψ
      ⟨F.poincare 0 A ψ, S.wightman.poincare_domain 0 A ψ ψ.2⟩ rfl

end GapFromTarget.Dictionary.Sector
