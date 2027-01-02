import SeedAnnulus.Remainder

/-! Take the actual selected subset. Distinct selected scalar parents at one site use distinct components of the genuine positive square. -/
namespace XuGap.SeedAnnulus
noncomputable section
open scoped BigOperators

open ActualSixPhysicalRows851 ActualOwnerEnergyBinding851 ActualCompulsoryOwnerFinal851
open scoped Matrix
variable {Y F B C K A : Type} [Fintype F] [Fintype B] [Fintype C] [Fintype K]
    [Fintype A] [DecidableEq C] (D : Rows F B C K)
variable (own : Y → Bool) (fine : F → Y) (noise : B → Y)
    (anchor : A → Y) (selected : A → Bool) (cur : A → ℝ) {w L t : ℝ}

def selectedAt := Finset.univ.filter (fun a => own (anchor a) = true ∧ selected a = true)

theorem minus :
    negativeAffine own anchor selected cur =
      -(∑ a ∈ selectedAt own anchor selected, (cur a)^2/2) := by
  simp only [selectedAt,negativeAffine,Finset.sum_filter,← Finset.sum_neg_distrib,
    neg_div]
  apply Finset.sum_congr rfl
  intro a _
  split <;> simp

structure Match (w L t : ℝ) where
  index : A → InputRow F B
  affine : A → ℝ
  inj : Set.InjOn index (selectedAt own anchor selected)
  same : ∀ a ∈ selectedAt own anchor selected, parent fine noise (index a) = anchor a
  value : ∀ a ∈ selectedAt own anchor selected,
    cur a = Real.sqrt w*(affine a - pull D (index a))
  trueCap : ∀ a ∈ selectedAt own anchor selected, |shift D (index a)| ≤ L*t
  error : ∀ a ∈ selectedAt own anchor selected, |affine a - eAll D (index a)| ≤ L*t^2

omit [Fintype K] [DecidableEq C] in
theorem subtract (hw : 0 ≤ w) (ht : 0 ≤ t) (hu : t ≤ 1) (hl : 0 ≤ L)
    (M : Match D own fine noise anchor selected cur w L t) :
    -(w*(2*L^2*t^3)*(selectedAt own anchor selected).card) ≤
    w*(∑ i ∈ rawOwned own (parent fine noise), (shift D i)^2/2) +
      negativeAffine own anchor selected cur := by
  let S := selectedAt own anchor selected
  have hs : ∀ a ∈ S, M.index a ∈ rawOwned own (parent fine noise) := by
    intro a ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
      rw [M.same a ha]
      exact (Finset.mem_filter.mp ha).2.1⟩
  have hg := partial_sum _ _ _ M.inj hs (fun i => (shift D i)^2/2) (fun i => by positivity)
  have h : (∑ a ∈ S, (cur a)^2/2) ≤
      ∑ a ∈ S, (w*((shift D (M.index a))^2/2) + w*(2*L^2*t^3)) := by
    apply Finset.sum_le_sum
    intro a ha
    rw [M.value a ha]
    exact remainder hw ht hu hl (M.trueCap a ha) (M.error a ha)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul] at h
  rw [minus]
  unfold S at h hg
  linarith only [h,mul_le_mul_of_nonneg_left hg hw]

end
end XuGap.SeedAnnulus
#print axioms XuGap.SeedAnnulus.selectedAt
#print axioms XuGap.SeedAnnulus.minus
#print axioms XuGap.SeedAnnulus.Match
#print axioms XuGap.SeedAnnulus.subtract
