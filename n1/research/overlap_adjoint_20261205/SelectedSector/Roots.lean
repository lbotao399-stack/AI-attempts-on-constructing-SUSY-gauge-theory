import SelectedSector.Coefficient

/-! A real positive common square gives two possible unshifted reads.
If the common state respects the sign change, both sets have mass 1/2. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 900000

variable {Λ : Type} [MeasurableSpace Λ] {μ : Measure Λ} {v : Λ → ℂ}

theorem roots {ξ z : ℂ} (hp : 0 < ξ.re) (hi : ξ.im = 0) (h : z^2 = ξ) :
    z ≠ 0 ∧ (z = (Real.sqrt ξ.re : ℂ) ∨ z = -(Real.sqrt ξ.re : ℂ)) := by
  have hs : (Real.sqrt ξ.re : ℂ)^2 = ξ := by
    rw [←Complex.ofReal_pow,Real.sq_sqrt hp.le]
    exact Complex.ext rfl (by rw [Complex.ofReal_im,hi])
  refine ⟨?_,sq_eq_sq_iff_eq_or_eq_neg.mp (h.trans hs.symm)⟩
  intro hz
  rw [hz,zero_pow (by norm_num : 2 ≠ 0)] at h
  rw [←h,Complex.zero_re] at hp
  exact lt_irrefl _ hp

/-- The sign partition is measurable even if the field read has only
been identified up to the completion of the original probability. -/
theorem balance [IsProbabilityMeasure μ] (hv : Integrable v μ) (h0 : (∫ l, v l ∂μ) = 0)
    {r : ℂ} (hr : r ≠ 0) (hs : ∀ᵐ l ∂μ, v l = r ∨ v l = -r) :
    ∃ A : Set Λ, MeasurableSet A ∧ μ.real A = 1/2 ∧ μ.real Aᶜ = 1/2 ∧
      ∀ᵐ l ∂μ, (l ∈ A → v l = r) ∧ (l ∉ A → v l = -r) := by
  let m := hv.aestronglyMeasurable
  let A := {l | m.mk v l = r}
  have ha : MeasurableSet A := measurableSet_eq_fun m.measurable_mk measurable_const
  have he : ∀ᵐ l ∂μ, (l ∈ A → v l = r) ∧ (l ∉ A → v l = -r) := by
    filter_upwards [m.ae_eq_mk,hs] with l hl ht
    change (m.mk v l = r → _) ∧ (¬ m.mk v l = r → _)
    rw [←hl]
    exact ⟨id,ht.resolve_left⟩
  have hd : (fun l => v l + r) =ᵐ[μ] A.indicator (fun _ => 2*r) := by
    filter_upwards [he] with l hl
    by_cases hx : l ∈ A
    · rw [hl.1 hx,indicator_of_mem hx,two_mul]
    · simp [hl.2 hx,hx]
  have hu : μ.real univ = 1 := by simp [measureReal_def]
  have eq := integral_congr_ae hd
  rw [integral_add hv (integrable_const _),h0,zero_add,integral_const,hu,one_smul,
    integral_indicator ha,setIntegral_const,Complex.real_smul] at eq
  have hm : μ.real A = 1/2 := by
    apply Complex.ofReal_injective
    apply mul_right_cancel₀ hr
    push_cast
    linear_combination -(1/2 : ℂ) * eq
  exact ⟨A,ha,hm,by rw [measureReal_compl ha,hu,hm]; norm_num,he⟩

theorem hit_half {A : Set Λ} (hm : μ.real A = 1/2)
    {p : Λ → Prop} (hp : ∀ᵐ l ∂μ, p l) : ∃ l ∈ A, p l := by
  by_contra! he
  have h0 : μ A = 0 := measure_mono_null (fun l hl => he l hl) (ae_iff.mp hp)
  rw [measureReal_def,h0] at hm
  norm_num at hm

theorem both [IsProbabilityMeasure μ] (hv : Integrable v μ) (h0 : (∫ l, v l ∂μ) = 0)
    {r : ℂ} (hr : r ≠ 0) (hs : ∀ᵐ l ∂μ, v l = r ∨ v l = -r)
    {p : Λ → Prop} (hp : ∀ᵐ l ∂μ, p l) :
    ∃ l k, l ≠ k ∧ p l ∧ p k ∧ v l = r ∧ v k = -r := by
  obtain ⟨A,_,hm,hn,he⟩ := balance hv h0 hr hs
  obtain ⟨l,hl,hlp,hlv⟩ := hit_half hm (hp.and he)
  obtain ⟨k,hk,hkp,hkv⟩ := hit_half hn (hp.and he)
  exact ⟨l,k,fun h => hk (h ▸ hl),hlp,hkp,hlv.1 hl,hkv.2 hk⟩

#print axioms XuGap.SelectedSector.roots
#print axioms XuGap.SelectedSector.balance
#print axioms XuGap.SelectedSector.hit_half
#print axioms XuGap.SelectedSector.both
end XuGap.SelectedSector
