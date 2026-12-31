import ChargeLimit.DerivativeField

/-! Kinematics, weak temperedness, and a dense algebraic word domain
already imply both regularity assertions about the Poincaré operators.
The translation generators even preserve this domain. -/
noncomputable section
open Paper Complex
namespace ChargeLimit.Physical

variable {T : QuantumTheory} (V : Kinematics T) (t : Tempered T)
    (hd : Dense (T.domain : Set T.H)) (hp : ∀ v, v ∈ polynomials V)
include V t hd hp

theorem field_derivative (l : Paper.Field) (f : Test) (μ : Fin 4) {v w : T.domain}
    (h : HasDerivAt (orbit T μ v) (w:T.H) 0) :
    HasDerivAt (orbit T μ (T.field l f v))
      ((T.field l f w - T.field l (partialTest f μ) v:T.domain):T.H) 0 :=
  weak_to_strong V hd (strong_continuity V t hd hp _) (field_weak V t l f μ h)

theorem velocity (μ : Fin 4) (v : T.domain) :
    ∃ w : T.domain, HasDerivAt (orbit T μ v) (w:T.H) 0 := by
  have hv := hp v
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w,rfl⟩ := hx
    induction w with
    | nil =>
      refine ⟨0,?_⟩
      change HasDerivAt (orbit T μ T.vacuum) (0:T.H) 0
      unfold orbit
      simp only [V.vacuum_invariant]
      exact hasDerivAt_const _ _
    | cons e w ih =>
      rcases e with ⟨l,f⟩
      obtain ⟨d,h⟩ := ih
      exact ⟨_,field_derivative V t hd hp l f μ h⟩
  | zero =>
    refine ⟨0,?_⟩
    unfold orbit
    simp only [Submodule.coe_zero,map_zero]
    exact hasDerivAt_const _ _
  | add u v _ _ hu hv =>
    obtain ⟨a,ha⟩ := hu
    obtain ⟨b,hb⟩ := hv
    refine ⟨a+b,?_⟩
    unfold orbit
    simp only [Submodule.coe_add,map_add]
    exact ha.add hb
  | smul z v _ hv =>
    obtain ⟨a,ha⟩ := hv
    refine ⟨z • a,?_⟩
    unfold orbit
    simp only [Submodule.coe_smul,map_smul]
    exact ha.const_smul z

theorem momentum_preserves (μ : Fin 4) (v : T.domain) : T.momentum μ v ∈ T.domain := by
  obtain ⟨w,hw⟩ := velocity V t hd hp μ v
  change -I • deriv (orbit T μ v) 0 ∈ T.domain
  rw [hw.deriv]
  exact T.domain.smul_mem _ w.property

theorem sector_of_dense_words
    (cyc : Dense (Submodule.span ℂ {ψ : T.H | ∃ w, ψ = T.word w (vacuum V)} : Set T.H)) :
    SectorBase T where
  toKinematics := V
  cyclic := cyc
  tempered := t
  poincare_continuous := strong_continuity V t hd hp
  momentum_domain μ ψ hψ := ((velocity V t hd hp μ ⟨ψ,hψ⟩).choose_spec).differentiableAt

end ChargeLimit.Physical
