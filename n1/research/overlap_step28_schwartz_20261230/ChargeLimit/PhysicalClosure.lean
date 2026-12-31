import ChargeLimit.RealClosures
import ChargeLimit.Domain
import ChargeLimit.TargetLimits

/-! The same charges that enter the target have mutually adjoint
closures. Every real spinor combination is essentially self-adjoint
on the original domain. No mass gap or core axiom is needed. -/
noncomputable section
open Paper Matrix
open scoped InnerProductSpace
namespace ChargeLimit.Physical
variable {T : QuantumTheory}

def translationFlow (W : SectorBase T) (μ : Fin 4) : Flow T.domain where
  U t := T.poincare (t • EuclideanSpace.single μ 1) 1
  zero u := by simp [W.poincare_one]
  add t s u := by
    have he := W.poincare_mul (t • EuclideanSpace.single μ 1) (s • EuclideanSpace.single μ 1) 1 1
    rw [lorentz_one,one_mulVec,one_mul] at he
    rw [add_smul]
    exact congrArg (fun e : T.H ≃ₗᵢ[ℂ] T.H => e u) he
  cont u := (W.poincare_continuous u).comp
    ((continuous_id.smul (continuous_const (y:=EuclideanSpace.single μ (1:ℝ)))).prodMk (continuous_const (y:=(1:Spin))))
  stable t u := W.poincare_domain _ _ _ u.property
  diff u := W.momentum_domain μ _ u.property

def timeFlow (W : IsWightman T) : Flow T.domain := translationFlow (base W) 3

lemma velocity_norm (W : IsWightman T) (u : T.domain) :
    ‖T.momentum 3 u‖ = ‖(timeFlow W).velocity u‖ := by
  change ‖-Complex.I • (timeFlow W).velocity u‖ = _
  rw [norm_smul,norm_neg,Complex.norm_I,one_mul]

theorem translate_axis (W : IsWightman T) (a : Supersymmetry T) (μ : Fin 4) (α : Fin 2) :
    (translationFlow (base W) μ).Commutes (a.Q α) := by
  intro t u
  have he := a.covariant (t • EuclideanSpace.single μ 1) 1 α u ((translationFlow (base W) μ).act t u) rfl
  have ho : (1 : Spin).val = (1:Matrix (Fin 2) (Fin 2) ℂ) := rfl
  simpa [inv_one,ho,Matrix.one_apply,ite_smul] using! he.symm

theorem translates (W : IsWightman T) (a : Supersymmetry T) (α : Fin 2) :
    (timeFlow W).Commutes (a.Q α) := translate_axis W a 3 α

theorem controlled (W : IsWightman T) (a : Supersymmetry T) :
    Controlled (timeFlow W) a.Q a.Qstar where
  dense := domain_dense (base W)
  adj := a.adjoint
  commutes := translates W a
  energy u := by
    rw [familyEnergy,Paper.test_energy,← velocity_norm W,mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((Complex.re_le_norm _).trans (norm_inner_le_norm _ _)) (by norm_num)

theorem maximal_adjoint (W : IsWightman T) (a : Supersymmetry T) (α : Fin 2) :
    (operator (a.Q α)).closure = (operator (a.Qstar α)).adjoint ∧
    (operator (a.Qstar α)).closure = (operator (a.Q α)).adjoint :=
  (controlled W a).mutually_adjoint α

theorem closed_adjoint (W : IsWightman T) (a : Supersymmetry T) (α : Fin 2) :
    (operator (a.Q α)).closure.adjoint = (operator (a.Qstar α)).closure ∧
    (operator (a.Qstar α)).closure.adjoint = (operator (a.Q α)).closure :=
  (controlled W a).closed_adjoint α

theorem real_supercharges (W : IsWightman T) (a : Supersymmetry T) (b : Fin 2 → ℂ) :
    IsSelfAdjoint (operator (realForm a.Q a.Qstar b)).closure :=
  (controlled W a).real_selfadjoint b

theorem real_vacuum (W : IsWightman T) (a : Supersymmetry T) (b : Fin 2 → ℂ) :
    realForm a.Q a.Qstar b (vacuum (kin W)) = 0 := by
  rw [realForm,LinearMap.sum_apply]
  apply Finset.sum_eq_zero
  intro α _
  obtain ⟨hq,hs⟩ := a.vacuum α (vacuum (kin W)) rfl
  simp [hq,hs]

theorem real_algebra (a : Supersymmetry T) (b d : Fin 2 → ℂ) (u v : T.domain) :
    ⟪realForm a.Q a.Qstar b u,realForm a.Q a.Qstar d v⟫_ℂ +
    ⟪realForm a.Q a.Qstar d u,realForm a.Q a.Qstar b v⟫_ℂ =
      ∑ α, ∑ β, (b α * star (d β) + d α * star (b β)) *
        (2 * ∑ μ, sigma μ α β * ⟪(u:T.H),T.momentum μ v⟫_ℂ) :=
  real_clifford _ a.algebra a.algebra_zero b d u v

end ChargeLimit.Physical
