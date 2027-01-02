import VacuumContact
import VacuumTile

/-! Exact eventual stabilization at fixed outer test, profile independence by
conservation and withdrawal of the empty-word Ward limit. -/
namespace Paper.IsWightman
open Filter
open scoped Topology SchwartzMap InnerProductSpace
noncomputable section
set_option maxRecDepth 5000
set_option maxHeartbeats 1100000
variable {T : QuantumTheory}
local notation "Test" => 𝓢(Space,ℂ)
variable (hw : IsWightman T) (Ω : T.domain) (z y : ℂ) (α : Fin 2)

theorem vacuumForm_spec (hΩ : (Ω:T.H) = T.vacuum) :
    VacuumForm (hw.vacuumForm Ω z y α) :=
  ⟨hw.vacuumForm_nonneg Ω z y α,hw.vacuumForm_symm Ω z y α,
   hw.vacuumForm_shift Ω z y α hΩ,fun _ _ => hw.vacuumForm_local Ω z y α,
   hw.vacuumForm_continuous Ω z y α⟩

theorem vacuumForm_mixed {g h : ℕ → Test} (hg : IsChargeSequence g)
    (hh : IsChargeSequence h) (R S : ℕ) :
    hw.vacuumForm Ω z y α (g R) (h S) =
      (T.mixedRegulated z y g h α α Ω Ω (R,S)).re := by
  rw [vacuumForm_contact _ _ _ _ _ (hg.real_profile R) (hh.real_profile S),
    QuantumTheory.mixedRegulated,hg.conjugate_self,Submodule.coe_add,inner_add_right]

theorem vacuumForm_stable {f : Test} (hf : HasCompactSupport f) (hr : tileReal f)
    {g : ℕ → Test} (hg : IsChargeSequence g) :
    ∃ N : ℕ, ∀ R ≥ N, ∀ S ≥ N,
      hw.vacuumForm Ω z y α f (g R) = hw.vacuumForm Ω z y α f (g S) := by
  obtain ⟨N,hN⟩ := hg.spacelike_difference hg rfl hf
  refine ⟨N,fun R hR S hS => ?_⟩
  have hs (x : Space) : (g R - g S : Test) x = star ((g R - g S : Test) x) := by
    change g R x - g S x = star (g R x - g S x)
    rw [star_sub,← hg.real_profile R x,← hg.real_profile S x]
  apply sub_eq_zero.mp
  rw [← map_sub]
  rw [hw.vacuumForm_symm Ω z y α f (g R - g S)]
  exact hw.vacuumForm_local Ω z y α hs hr (hN R hR S hS)

/-- Only the single empty-word diagonal test is required. -/
theorem vacuumForm_curry (hΩ : (Ω:T.H) = T.vacuum)
    (hm : Tendsto (T.mixedRegulated z y chargeSequence chargeSequence α α Ω Ω)
      (atTop.curry atTop) (𝓝 (2 * ∑ μ, sigma μ α α * ⟪(Ω:T.H), T.momentum μ Ω⟫_ℂ))) :
    Tendsto (fun r : ℕ × ℕ =>
      hw.vacuumForm Ω z y α (chargeSequence r.1) (chargeSequence r.2))
      (atTop.curry atTop) (𝓝 0) := by
  have he (μ : Fin 4) : T.momentum μ Ω = 0 := by
    simp [QuantumTheory.momentum,hΩ,hw.vacuum_invariant]
  simp only [he,inner_zero_right,mul_zero,Finset.sum_const_zero] at hm
  have ht := (Complex.continuous_re.tendsto _).comp hm
  rw [Complex.zero_re] at ht
  exact ht.congr fun r => (hw.vacuumForm_mixed Ω z y α
    chargeSequence_isChargeSequence chargeSequence_isChargeSequence r.1 r.2).symm

theorem vacuumForm_tendsto (hΩ : (Ω:T.H) = T.vacuum)
    (hm : Tendsto (T.mixedRegulated z y chargeSequence chargeSequence α α Ω Ω)
      (atTop.curry atTop) (𝓝 (2 * ∑ μ, sigma μ α α * ⟪(Ω:T.H), T.momentum μ Ω⟫_ℂ)))
    (F : Test → ℝ) (hF : ∀ f : Test, HasCompactSupport f → tileReal f →
      ∀ᶠ S in atTop, hw.vacuumForm Ω z y α f (chargeSequence S) = F f) :
    Tendsto (fun R => F (chargeSequence R)) atTop (𝓝 0) := by
  intro s hs
  have ht : ∀ᶠ R in atTop, ∀ᶠ S in atTop,
      hw.vacuumForm Ω z y α (chargeSequence R) (chargeSequence S) ∈ s :=
    hw.vacuumForm_curry Ω z y α hΩ hm hs
  refine ht.mono fun R hR => ?_
  have hg := chargeSequence_isChargeSequence
  obtain ⟨S,hS,he⟩ := (hR.and (hF _ (hg.test_compact R) (hg.real_profile R))).exists
  change F (chargeSequence R) ∈ s
  rw [← he]
  exact hS

/-- Conservation on the current implies exact profile independence on the
real vacuum form against every fixed real compact probe. -/
theorem vacuumForm_conserved
    (hc : ∀ (f : Test) (df : Fin 4 → Test),
      (∀ μ x, df μ x = fderiv ℝ f x (EuclideanSpace.single μ 1)) →
      ∑ μ, T.supercurrent z y μ (Fin.castAdd 2 α) (df μ) = 0)
    {f : Test} (hf : HasCompactSupport f) (hr : tileReal f)
    {g h : ℕ → Test} (hg : IsChargeSequence g) (hh : IsChargeSequence h) :
    ∀ᶠ R in atTop, hw.vacuumForm Ω z y α f (g R) = hw.vacuumForm Ω z y α f (h R) := by
  have hs (l : Field) := hw.charge_word_stabilizes_conserved z y (Fin.castAdd 2 α)
    hc hg hh [(l,f)] (by simpa using hf) Ω
  filter_upwards [eventually_all.mpr hs] with R hR
  rw [vacuumForm_contact _ _ _ _ _ hr (hg.real_profile R),
    vacuumForm_contact _ _ _ _ _ hr (hh.real_profile R)]
  suffices he :
      T.currentReg z y (g R) α (T.conjugateReg z y f α Ω) +
      T.conjugateReg z y f α (T.currentReg z y (g R) α Ω) =
      T.currentReg z y (h R) α (T.conjugateReg z y f α Ω) +
      T.conjugateReg z y f α (T.currentReg z y (h R) α Ω) by rw [he]
  simp only [QuantumTheory.conjugateReg,QuantumTheory.conjugateCurrent,LinearMap.sum_apply,
    LinearMap.smul_apply,map_sum,map_smul,← Finset.sum_add_distrib,← smul_add]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  cases m with
  | bilinear u => simp [conjugation]
  | strength r s a =>
    congr 1
    simpa only [QuantumTheory.currentReg,QuantumTheory.word,List.foldr_cons,List.foldr_nil,chargeWordSign,
      chargeFieldSign,Field.fermionic,if_true,mul_one,neg_one_smul,sub_neg_eq_add]
      using hR (.strength r s a)

end
end Paper.IsWightman
