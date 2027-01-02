import ChargeTimeIndependence

/-! The physical anticommutator of the adjoint current and the current.
Only the comparison to the symmetric real form requires real profiles. -/
namespace Paper
open Filter
open scoped Topology SchwartzMap InnerProductSpace
noncomputable section
variable {T : QuantumTheory}
local notation "Test" => 𝓢(Space,ℂ)

namespace IsWightman

theorem current_conjugate_local (hw : IsWightman T)
    (z y : ℂ) (μ α ν β : Fin 4) (g f : Test)
    (hs : ∀ x ∈ tsupport g, ∀ u ∈ tsupport f, lorentzForm (x-u) (x-u) < 0)
    (χ : T.domain) :
    T.supercurrent z y μ α g (T.conjugateCurrent z y ν β f χ) =
      -T.conjugateCurrent z y ν β f (T.supercurrent z y μ α g χ) := by
  simp only [QuantumTheory.conjugateCurrent,LinearMap.sum_apply,LinearMap.smul_apply,
    map_sum,map_smul,← Finset.sum_neg_distrib,← smul_neg]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  cases m with
  | bilinear u => simp [conjugation]
  | strength r s a =>
    rw [hw.supercurrent_local _ _ _ _ _ _ _ hs]
    simp [chargeFieldSign,Field.fermionic]

end IsWightman

namespace IsWightman
variable (hw : IsWightman T) (Ω : T.domain) (z y : ℂ) (α : Fin 2)

private def realGram (L : Test →ₗ[ℂ] T.H) : Test →ₗ[ℝ] Test →ₗ[ℝ] ℝ :=
  letI := InnerProductSpace.rclikeToReal ℂ T.H
  (innerₗ T.H).compl₁₂ (L.restrictScalars ℝ) (L.restrictScalars ℝ)

/-- A symmetric real form on all profiles, including complex ones. -/
def vacuumForm : Test →ₗ[ℝ] Test →ₗ[ℝ] ℝ :=
  realGram (T:=T) (T.domain.subtype.comp (hw.currentVacuumMap z y 3 (Fin.castAdd 2 α) Ω)) +
  realGram (T:=T) (T.domain.subtype.comp (hw.adjointVacuumMap z y 3 (Fin.castAdd 2 α) Ω))

theorem vacuumForm_apply (f g : Test) :
    hw.vacuumForm Ω z y α f g =
    (⟪(T.currentReg z y f α Ω:T.H),(T.currentReg z y g α Ω:T.H)⟫_ℂ).re +
    (⟪(T.conjugateReg z y f α Ω:T.H),(T.conjugateReg z y g α Ω:T.H)⟫_ℂ).re := by
  unfold QuantumTheory.currentReg QuantumTheory.conjugateReg
  rw [← hw.currentVacuumMap_apply,← hw.currentVacuumMap_apply,
    ← hw.adjointVacuumMap_apply,← hw.adjointVacuumMap_apply]
  rfl

private theorem re_swap (a b : T.H) : (⟪a,b⟫_ℂ).re = (⟪b,a⟫_ℂ).re :=
  inner_re_symm (𝕜:=ℂ) a b

theorem vacuumForm_symm (f g : Test) :
    hw.vacuumForm Ω z y α f g = hw.vacuumForm Ω z y α g f := by
  rw [vacuumForm_apply,vacuumForm_apply]
  exact congrArg₂ (· + ·) (re_swap (T:=T) _ _) (re_swap (T:=T) _ _)

theorem vacuumForm_shift (hΩ : (Ω:T.H) = T.vacuum) (a : Space) (f g : Test) :
    hw.vacuumForm Ω z y α (chargeShift a f) (chargeShift a g) = hw.vacuumForm Ω z y α f g := by
  simp only [vacuumForm_apply,QuantumTheory.currentReg,QuantumTheory.conjugateReg,
    ← hw.currentVacuumMap_apply,← hw.adjointVacuumMap_apply,
    ← hw.currentVacuumMap_shift _ _ _ _ Ω hΩ,← hw.adjointVacuumMap_shift _ _ _ _ Ω hΩ,
    LinearIsometryEquiv.inner_map_map]

theorem vacuumForm_continuous :
    Continuous fun p : Test × Test => hw.vacuumForm Ω z y α p.1 p.2 := by
  have hs (J : Test →ₗ[ℂ] T.domain)
      (hJ : ∀ ψ : T.domain, Continuous fun f => ⟪(ψ:T.H),(J f:T.H)⟫_ℂ) :
      Continuous fun p : Test × Test => (⟪(J p.1:T.H),(J p.2:T.H)⟫_ℂ).re := by
    have hc : Continuous (fun f => (J f:T.H)) := by
      refine hw.strong_schwartz (T.domain.subtype.comp J) (fun χ => ?_)
      have he := (hJ χ).star
      simp only [← starRingEnd_apply,inner_conj_symm] at he
      exact he
    exact Complex.continuous_re.comp ((hc.comp continuous_fst).inner (𝕜:=ℂ)
      (hc.comp continuous_snd))
  simp only [vacuumForm_apply,QuantumTheory.currentReg,QuantumTheory.conjugateReg,
    ← hw.currentVacuumMap_apply,← hw.adjointVacuumMap_apply]
  exact (hs _ (hw.currentVacuumMap_tempered _ _ _ _ _)).add
    (hs _ (hw.adjointVacuumMap_tempered _ _ _ _ _))

theorem vacuumForm_contact {f g : Test} (hf : ∀ x, f x = star (f x))
    (hg : ∀ x, g x = star (g x)) :
    hw.vacuumForm Ω z y α f g =
    (⟪(Ω:T.H),((T.currentReg z y g α (T.conjugateReg z y f α Ω) +
      T.conjugateReg z y f α (T.currentReg z y g α Ω):T.domain):T.H)⟫_ℂ).re := by
  rw [vacuumForm_apply,Submodule.coe_add,inner_add_right,Complex.add_re]
  unfold QuantumTheory.currentReg QuantumTheory.conjugateReg
  rw [← hw.conjugateCurrent_adjoint _ _ _ _ _ _ hg Ω,
    ← hw.supercurrent_adjoint _ _ _ _ _ _ hf Ω,add_comm]
  exact congrArg (· + _) (re_swap (T:=T) _ _)

theorem vacuumForm_local {f g : Test} (hf : ∀ x, f x = star (f x))
    (hg : ∀ x, g x = star (g x))
    (hs : ∀ x ∈ tsupport f, ∀ u ∈ tsupport g, lorentzForm (x-u) (x-u) < 0) :
    hw.vacuumForm Ω z y α f g = 0 := by
  rw [vacuumForm_symm,vacuumForm_contact _ _ _ _ _ hg hf]
  unfold QuantumTheory.currentReg QuantumTheory.conjugateReg
  rw [hw.current_conjugate_local _ _ _ _ _ _ _ _ hs,neg_add_cancel,Submodule.coe_zero,
    inner_zero_right,Complex.zero_re]

theorem vacuumForm_nonneg (f : Test) : 0 ≤ hw.vacuumForm Ω z y α f f := by
  have he (u : T.H) : (⟪u,u⟫_ℂ).re = ‖u‖^2 := inner_self_eq_norm_sq (𝕜:=ℂ) _
  rw [vacuumForm_apply,he,he]
  exact add_nonneg (sq_nonneg _) (sq_nonneg _)

end IsWightman
end
end Paper
