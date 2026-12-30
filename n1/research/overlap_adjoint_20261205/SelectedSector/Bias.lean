import SelectedSector.Coverage

/-! Two roots need not have equal probability. Measure their
imbalance from one original vacuum expectation, and intersect both
signs with a single set of successful site tests. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1200000


variable {Λ : Type} [MeasurableSpace Λ] {μ : Measure Λ} [IsProbabilityMeasure μ]
    {v : Λ → ℂ} {B : Set Λ}

theorem biased (hv : Integrable v μ) {r : ℂ} (hs : ∀ᵐ l ∂μ, v l = r ∨ v l = -r) :
    ∃ A : Set Λ, MeasurableSet A ∧
      (∫ l, v l ∂μ).re = (2*μ.real A - 1)*r.re ∧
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
  rw [integral_add hv (integrable_const _),integral_const,hu,one_smul,
    integral_indicator ha,setIntegral_const,Complex.real_smul] at eq
  have h := congrArg Complex.re eq
  simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    Complex.re_ofNat,Complex.im_ofNat,zero_mul,sub_zero] at h
  exact ⟨A,ha,by linarith only [h],he⟩

theorem hit_mass {A : Set Λ} (hA : MeasurableSet A) (h : 1 < μ.real B + μ.real A)
    {p : Λ → Prop} (hp : ∀ᵐ l ∂μ, p l) : ∃ l ∈ B ∩ A, p l := by
  have ht := measureReal_union_add_inter (μ:=μ) (s:=B) hA
  have h₀ : μ.real (B ∪ A) ≤ μ.real univ := measureReal_mono (subset_univ _)
  have hu : μ.real univ = 1 := by simp [measureReal_def]
  by_contra! hn
  have hh : μ (B ∩ A) = 0 := measure_mono_null (fun l hl => hn l hl) (ae_iff.mp hp)
  have he : μ.real (B ∩ A) = 0 := by simp [measureReal_def,hh]
  linarith

theorem meet_both (hv : Integrable v μ) {r : ℂ} (hr : 0 < r.re)
    (hs : ∀ᵐ l ∂μ, v l = r ∨ v l = -r)
    (hb : |(∫ l, v l ∂μ).re| < (2*μ.real B-1)*r.re)
    {w : Λ → ℂ} (he : v =ᵐ[μ] w) {p : Λ → Prop} (hp : ∀ᵐ l ∂μ, l ∈ B → p l) :
    ∃ l k, l ∈ B ∧ k ∈ B ∧ l ≠ k ∧ p l ∧ p k ∧ w l = r ∧ w k = -r := by
  obtain ⟨A,hA,hb₀,hv₀⟩ := biased hv hs
  rw [hb₀,abs_lt] at hb
  have hm : 1 < μ.real B + μ.real A := by
    apply (mul_lt_mul_right hr).mp
    linarith only [hb.1]
  have hn : 1 < μ.real B + μ.real Aᶜ := by
    have hu : μ.real univ = 1 := by simp [measureReal_def]
    rw [measureReal_compl hA,hu]
    apply (mul_lt_mul_right hr).mp
    linarith only [hb.2]
  obtain ⟨l,⟨hlb,hl⟩,hlp,hle,hlv⟩ := hit_mass hA hm (hp.and (he.and hv₀))
  obtain ⟨k,⟨hkb,hk⟩,hkp,hke,hkv⟩ := hit_mass hA.compl hn (hp.and (he.and hv₀))
  exact ⟨l,k,hlb,hkb,fun h => hk (h ▸ hl),hlp hlb,hkp hkb,
    hle.symm.trans (hlv.1 hl),hke.symm.trans (hkv.2 hk)⟩

#print axioms XuGap.SelectedSector.biased
#print axioms XuGap.SelectedSector.hit_mass
#print axioms XuGap.SelectedSector.meet_both
end XuGap.SelectedSector
