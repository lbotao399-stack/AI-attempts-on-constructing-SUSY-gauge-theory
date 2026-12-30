import SelectedSector.Phases

/-! A set covering more than half of the central probability meets
both signs, even after discarding a common null set. The mass of
each intersection is bounded from below. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 900000

variable {Λ : Type} [MeasurableSpace Λ] {μ : Measure Λ} [IsProbabilityMeasure μ]

theorem covered_half {A B : Set Λ} (hA : MeasurableSet A) (ha : μ.real A = 1/2) :
    μ.real B - 1/2 ≤ μ.real (B ∩ A) := by
  have hu : μ.real univ = 1 := by simp [measureReal_def]
  have h := measureReal_union_add_inter (μ:=μ) (s:=B) hA
  have e : μ.real (B ∪ A) ≤ μ.real univ := measureReal_mono (subset_univ _)
  linarith

theorem hit_covered {A B : Set Λ} (hA : MeasurableSet A) (ha : μ.real A = 1/2)
    (hb : 1/2 < μ.real B) {p : Λ → Prop} (hp : ∀ᵐ l ∂μ, p l) :
    ∃ l ∈ B ∩ A, p l := by
  have he := lt_of_lt_of_le (sub_pos.mpr hb) (covered_half (B:=B) hA ha)
  by_contra! h
  have hn : μ (B ∩ A) = 0 := measure_mono_null (fun l hl => h l hl) (ae_iff.mp hp)
  rw [measureReal_def,hn] at he
  norm_num at he

variable {H ι : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H} {F : ContinuumFields S.resolution ι}
    {C : Common S F Λ} {i : ι} {a : OriginalRealCompactTest} {r : ℂ}

theorem Split.covered (V : Split C i a r) {v : Λ → ℂ}
    (hv : C.rn (single F i a) =ᵐ[C.ν] v) {B : Set Λ} (hb : 1/2 < C.ν.real B)
    {p : Λ → Prop} (hp : ∀ᵐ l ∂C.ν, l ∈ B → p l) :
    ∃ l k, l ∈ B ∧ k ∈ B ∧ l ≠ k ∧ p l ∧ p k ∧ v l = r ∧ v k = -r := by
  letI := C.probability
  obtain ⟨l,⟨hlb,hl⟩,hlp,hle,hlv⟩ :=
    hit_covered V.measurable V.plus hb (hp.and (hv.and V.signs))
  obtain ⟨k,⟨hkb,hk⟩,hkp,hke,hkv⟩ :=
    hit_covered V.measurable.compl V.minus hb (hp.and (hv.and V.signs))
  exact ⟨l,k,hlb,hkb,fun h => hk (h ▸ hl),hlp hlb,hkp hkb,
    hle.symm.trans (hlv.1 hl),hke.symm.trans (hkv.2 hk)⟩

#print axioms XuGap.SelectedSector.covered_half
#print axioms XuGap.SelectedSector.hit_covered
#print axioms XuGap.SelectedSector.Split.covered
end XuGap.SelectedSector
