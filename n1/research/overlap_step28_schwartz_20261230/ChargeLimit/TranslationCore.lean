import ChargeLimit.Cores
import ChargeLimit.PhysicalClosure
import ChargeLimit.CompactOperators

/-! The same dense invariant space is a graph core for the closed
charges and all four translation generators. Commutation with the
generators is an operator equality on this space. -/
noncomputable section
open Paper Matrix
open scoped InnerProductSpace
namespace ChargeLimit

lemma Flow.differentiate {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {D : Submodule ℂ H} (F : Flow D) (P q s : Module.End ℂ D)
    (hd : Dense (D : Set H)) (hP : ∀ v, (P v:H) = F.generator v)
    (ha : ∀ u v : D, ⟪(s u:H),(v:H)⟫_ℂ = ⟪(u:H),(q v:H)⟫_ℂ)
    (hq : ∀ t v, (q (F.act t v):H) = F.U t (q v)) :
    Commute P q := by
  change P * q = q * P
  ext v
  apply hd.eq_of_inner_right ℂ
  intro b hb
  let u : D := ⟨b,hb⟩
  have he : (fun t => ⟪(u:H),F.U t (q v)⟫_ℂ) = fun t => ⟪(s u:H),F.U t v⟫_ℂ := by
    funext t
    rw [← hq]
    exact (ha u (F.act t v)).symm
  have h₁ := (hasDerivAt_const (0:ℝ) (u:H)).inner ℂ (F.diff (q v)).hasDerivAt
  have h₂ := (hasDerivAt_const (0:ℝ) (s u:H)).inner ℂ (F.diff v).hasDerivAt
  simp only [inner_zero_left,add_zero] at h₁ h₂
  rw [he] at h₁
  have h : ⟪(u:H),F.velocity (q v)⟫_ℂ = ⟪(s u:H),F.velocity v⟫_ℂ := h₁.unique h₂
  change ⟪(u:H),(P (q v):H)⟫_ℂ = ⟪(u:H),(q (P v):H)⟫_ℂ
  rw [← ha,hP,hP,generator,LinearMap.smul_apply,LinearMap.smul_apply,inner_smul_right,
    inner_smul_right,h]

namespace Physical.CompactVectors
variable {T : QuantumTheory} (W : IsWightman T) (a : Supersymmetry T)

lemma stable (μ : Fin 4) (t : ℝ) (u : space (kin W)) :
    (translationFlow (base W) μ).U t u ∈ space (kin W) :=
  invariant (kin W) _ _ u.property

def flow (μ : Fin 4) : Flow (space (kin W)) :=
  (translationFlow (base W) μ).onDomain (sub (kin W)) (stable W μ)

def momentum (μ : Fin 4) : T.H →ₗ.[ℂ] T.H :=
  operator (translationFlow (base W) μ).generator

theorem momentum_apply (μ : Fin 4) (x : T.domain) :
    momentum W μ x = T.momentum μ x := rfl

theorem momentum_closed (μ : Fin 4) :
    IsSelfAdjoint (momentum W μ).closure ∧ (momentum W μ).closure.HasCore (space (kin W)) :=
  ⟨(translationFlow (base W) μ).generator_selfadjoint (domain_dense (base W)),
    (translationFlow (base W) μ).generator_core (sub (kin W)) (dense W) (stable W μ)⟩

theorem momentum_domain (μ : Fin 4) (x : T.H) :
    x ∈ (momentum W μ).closure.domain ↔ DifferentiableAt ℝ (orbit T μ x) 0 :=
  (translationFlow (base W) μ).generator_domain (domain_dense (base W)) x

theorem momentum_graph (μ : Fin 4) (x y : T.H) :
    (x,y) ∈ (momentum W μ).closure.graph ↔ HasDerivAt (orbit T μ x) (Complex.I • y) 0 :=
  (translationFlow (base W) μ).generator_graph (domain_dense (base W)) x y

theorem supercharge_core :
    (∀ α, (operator (a.Q α)).closure.HasCore (space (kin W)) ∧
      (operator (a.Qstar α)).closure.HasCore (space (kin W))) ∧
    ∀ b, (operator (realForm a.Q a.Qstar b)).closure.HasCore (space (kin W)) :=
  (controlled W a).common_core (sub (kin W)) (dense W) (stable W 3)

theorem commute_Q (μ : Fin 4) (α : Fin 2) : Commute (P W a μ) (Q W a α) :=
  (flow W μ).differentiate _ _ (S W a α) (dense W) (P_value W a μ) (adj W a α)
    (fun t v => translate_axis W a μ α t (incl _ v))

theorem commute_S (μ : Fin 4) (α : Fin 2) : Commute (P W a μ) (S W a α) :=
  (flow W μ).differentiate _ _ (Q W a α) (dense W) (P_value W a μ) (adj' W a α)
    (fun t v => (translate_axis W a μ α).dual (domain_dense (base W)) (a.adjoint α) t (incl _ v))

theorem commute_P (μ ν : Fin 4) : Commute (P W a μ) (P W a ν) := by
  have h (α β : Fin 2) : Commute (P W a μ) (cross W a α β) :=
    ((commute_Q W a μ α).mul_right (commute_S W a μ β)).add_right
      ((commute_S W a μ β).mul_right (commute_Q W a μ α))
  change P W a μ * (∑ β, ∑ α, (sigma ν β α / 4) • cross W a α β) =
    (∑ β, ∑ α, (sigma ν β α / 4) • cross W a α β) * P W a μ
  simp only [Finset.mul_sum,Finset.sum_mul,mul_smul_comm,smul_mul_assoc,(h _ _).eq]

end Physical.CompactVectors
end ChargeLimit
