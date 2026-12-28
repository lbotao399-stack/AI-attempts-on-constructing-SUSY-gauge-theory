import XuGap.RetainedMass

/-!
# Two-sided estimate using the exact four-dimensional mass
-/

noncomputable section
open Matrix Module Finset
namespace XuGap

variable {n : ℕ} [NeZero n] {D K : CBlock (FullSlot n)}
    {I : Type} [Fintype I] [DecidableEq I] {bad : I → Finset I}
    {f : I → BoxSite n → ℝ}

omit [DecidableEq I] in
theorem plusKernel.coarse_exact (k : plusKernel D K) (h : chargedOverlap D)
    (hd : finrank ℂ (LinearMap.ker D.mulVecLin) = 4) (hf : TestPartition f) :
    let t := boxWeight f (siteMass K)
    let u := boxOverlap f (siteOverlap K)
    (∀ i, 0 ≤ t i) ∧ ∑ i, t i = 2 ∧ (∀ i j, 0 ≤ u i j) ∧
      (∀ i, ∑ j, u i j = t i) ∧ ∀ i j, 0 ≤ pairMinor t u i j := by
  have g := k.site_frame h hd
  refine ⟨fun _ => sum_nonneg fun x _ => mul_nonneg (hf.positive _ x) (g.positive x),
    (hf.total _).trans (k.site_total h hd),?_,?_,?_⟩
  · intro i j
    exact sum_nonneg fun x _ => mul_nonneg (hf.positive i x)
      (sum_nonneg fun y _ => mul_nonneg (hf.positive j y) (g.overlap x y))
  · intro i
    simp only [boxOverlap]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [← mul_sum,hf.total,k.site_bessel h]
  · intro i j
    rw [coarse_minor_sum]
    exact sum_nonneg fun x _ => sum_nonneg fun y _ =>
      mul_nonneg (mul_nonneg (hf.positive i x) (hf.positive j y)) (k.site_minor_nonneg h x y)

def crowding (t : I → ℝ) (bad : I → Finset I) :=
  ∑ i, t i * (∑ j ∈ bad i, t j)

theorem plusKernel.sum_range (k : plusKernel D K) (h : chargedOverlap D) (hn : Even n)
    (hd : finrank ℂ (LinearMap.ker D.mulVecLin) = 4) (hf : TestPartition f)
    (hs : ∀ i j, j ∉ bad i → ∀ x, f i x * f j x = 0) :
    let W := outsidePairs bad (fun i j => plusPairValue D (f i) (f j))
    let t := boxWeight f (siteMass K)
    (2 - crowding t bad) * reducedPf D K ≤ W ∧ W ≤ 2 * reducedPf D K := by
  obtain ⟨_,hm,hu,hb,hp⟩ := k.coarse_exact h hd hf
  have hx := (k.reduced_pos h hn).le
  dsimp only
  rw [k.partition_response h hn hd hf hs]
  exact ⟨mul_le_mul_of_nonneg_right (retained_mass_lower hm hu (fun i => (hb i).le)) hx,
    mul_le_mul_of_nonneg_right (retained_mass_upper hm hb hp) hx⟩

theorem plusKernel.sum_window (k : plusKernel D K) (h : chargedOverlap D) (hn : Even n)
    (hd : finrank ℂ (LinearMap.ker D.mulVecLin) = 4) (hf : TestPartition f)
    (hs : ∀ i j, j ∉ bad i → ∀ x, f i x * f j x = 0)
    {B : I → Finset (BoxSite n)} {ρ δ : ℝ} (hc : CoversDiscarded bad B f)
    (ht : ∀ x, siteMass K x ≤ ρ) (ha : ∀ i, ((B i).card:ℝ) * ρ ≤ δ) :
    2*(1-δ) * reducedPf D K ≤ outsidePairs bad (fun i j => plusPairValue D (f i) (f j)) := by
  obtain ⟨hp,hm,hu,hb,_⟩ := k.coarse_exact h hd hf
  rw [k.partition_response h hn hd hf hs]
  apply mul_le_mul_of_nonneg_right _ (k.reduced_pos h hn).le
  apply retained_local_lower hp hm hu (fun i => (hb i).le)
  intro i
  have he := sum_le_card_nsmul (B i) (siteMass K) ρ (fun x _ => ht x)
  rw [nsmul_eq_mul] at he
  exact (hf.window hc (k.site_frame h hd).positive i).trans (he.trans (ha i))

end XuGap

#print axioms XuGap.plusKernel.coarse_exact
#print axioms XuGap.plusKernel.sum_range
#print axioms XuGap.plusKernel.sum_window
