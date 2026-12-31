import ChargeLimit.Step28
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Momentum as a form on the target domain. We need symmetry there,
never invariance of the domain under the unbounded generator. -/
noncomputable section
open Paper Complex Filter
open scoped Topology InnerProductSpace
namespace ChargeLimit.Physical
variable {T : QuantumTheory}

def orbit (T : QuantumTheory) (μ : Fin 4) (u : T.H) (t : ℝ) :=
  T.poincare (t • EuclideanSpace.single μ 1) 1 u

lemma orbit_at_zero (W : Kinematics T) (μ : Fin 4) (u : T.H) : orbit T μ u 0 = u := by
  simp [orbit,W.poincare_one]

lemma momentum_vacuum (W : Kinematics T) (μ : Fin 4) : T.momentum μ T.vacuum = 0 := by
  simp [QuantumTheory.momentum,W.vacuum_invariant]

theorem momentum_symmetric (W : SectorBase T) (μ : Fin 4) (ψ χ : T.domain) :
    ⟪T.momentum μ ψ,(χ:T.H)⟫_ℂ = ⟪(ψ:T.H),T.momentum μ χ⟫_ℂ := by
  have hp : HasDerivAt (orbit T μ ψ) (deriv (orbit T μ ψ) 0) 0 :=
    (W.momentum_domain μ _ ψ.property).hasDerivAt
  have hc : HasDerivAt (orbit T μ χ) (deriv (orbit T μ χ) 0) 0 :=
    (W.momentum_domain μ _ χ.property).hasDerivAt
  have he := hp.inner ℂ hc
  have ht : (fun t => ⟪orbit T μ ψ t,orbit T μ χ t⟫_ℂ) =
      fun _ => ⟪(ψ:T.H),(χ:T.H)⟫_ℂ := by
    ext t
    simp [orbit]
  rw [ht,orbit_at_zero (kinBase W),orbit_at_zero (kinBase W)] at he
  have hz := he.unique (hasDerivAt_const (0:ℝ) ⟪(ψ:T.H),(χ:T.H)⟫_ℂ)
  change ⟪-I • deriv (orbit T μ ψ) 0,(χ:T.H)⟫_ℂ =
    ⟪(ψ:T.H),-I • deriv (orbit T μ χ) 0⟫_ℂ
  rw [inner_smul_left,inner_smul_right,map_neg,Complex.conj_I,neg_neg,
    ← add_eq_zero_iff_neg_eq.mp hz]
  ring

def momentumForm (T : QuantumTheory) (k : Fin 4 → ℂ) (u : T.domain) (v : T.H) :=
  ∑ μ, k μ * ⟪T.momentum μ u,v⟫_ℂ

/-- The right side of the finite local algebra, for a word and its
formal adjoint. Meaningful even if Pχ is outside the field domain. -/
def drift (k : Fin 4 → ℂ) (A B : Op T) (u v : T.domain) :=
  momentumForm T k u (A v) - momentumForm T k (B u) v

lemma drift_one (T : QuantumTheory) (k : Fin 4 → ℂ) (u v : T.domain) :
    drift k 1 1 u v = 0 := sub_self _

lemma drift_mul (k : Fin 4 → ℂ) (A B C D : Op T) (u v : T.domain) :
    drift k (A*C) (D*B) u v = drift k A B u (C v) + drift k C D (B u) v := by
  unfold drift
  rw [sub_add_sub_cancel]
  rfl

lemma drift_vacuum (W : SectorBase T) (k : Fin 4 → ℂ) (A B : Op T) (u : T.domain) :
    drift k A B u (vacuum (kinBase W)) = momentumForm T k u (A (vacuum (kinBase W))) := by
  suffices h : momentumForm T k (B u) (vacuum (kinBase W)) = 0 by rw [drift,h,sub_zero]
  apply Finset.sum_eq_zero
  intro μ _
  rw [momentum_symmetric W]
  change k μ * ⟪(B u:T.H),T.momentum μ T.vacuum⟫_ℂ = 0
  rw [momentum_vacuum (kinBase W),inner_zero_right,mul_zero]

lemma continuous_momentumForm (k : Fin 4 → ℂ) (u : T.domain) :
    Continuous (momentumForm T k u) := by
  unfold momentumForm
  fun_prop

def mixedWeight (α β : Fin 2) (μ : Fin 4) : ℂ := 2 * sigma μ α β

lemma momentumForm_mixed (W : SectorBase T) (α β : Fin 2) (ψ χ : T.domain) :
    momentumForm T (mixedWeight α β) ψ χ =
      2 * ∑ μ, sigma μ α β * ⟪(ψ:T.H),T.momentum μ χ⟫_ℂ := by
  unfold momentumForm mixedWeight
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro μ _
  rw [momentum_symmetric W,mul_assoc]

end ChargeLimit.Physical
