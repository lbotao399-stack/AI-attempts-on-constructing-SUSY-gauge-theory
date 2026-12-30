import XuGap.CapGrid

/-!
# A finite angular average on the punctured cone strip
-/

noncomputable section

open MeasureTheory Real Filter Topology

open scoped SchwartzMap FourierTransform ContDiff ENat InnerProductSpace

namespace XuGap

variable {E d δ : ℝ}

abbrev CapGrid (E d δ : ℝ) := CapIndex E d δ × CapIndex E d δ

def capWindow (i : CapGrid E d δ) :=
  turnSet (capStep E d i.1) (capStep E d i.2) (highBand E d)

theorem capWindow_disjoint (he : 0 < E) (he' : E ≤ 1) (hd : 0 < d) (hδ : δ ≤ 1/2) :
    Pairwise fun i j : CapGrid E d δ => Disjoint (capWindow i) (capWindow j) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro p hi hj
  obtain ⟨ht,hi₁,hi₂⟩ := turnSet_center he he' (capStep_disk he hd hδ i.1 i.2) hi
  obtain ⟨_,hj₁,hj₂⟩ := turnSet_center he he' (capStep_disk he hd hδ j.1 j.2) hj
  exact hij (Prod.ext (Fin.ext (capStep_eq he hd ht hi₁ hj₁))
    (Fin.ext (capStep_eq he hd ht hi₂ hj₂)))

theorem capWindow_sum (μ : Measure (ℝ × Spatial)) [IsFiniteMeasure μ]
    (he : 0 < E) (he' : E ≤ 1) (hd : 0 < d) (hδ : δ ≤ 1/2) :
    ∑ i : CapGrid E d δ, μ.real (capWindow i) ≤ μ.real (coneStrip (2*E^2)) := by
  have hm (i : CapGrid E d δ) : MeasurableSet (capWindow i) :=
    turnSet_measurable _ _ (highBand_measurable _ _)
  rw [← measureReal_iUnion_fintype (capWindow_disjoint he he' hd hδ) hm]
  exact measureReal_mono (Set.iUnion_subset fun _ _ hp => turnSet_strip hp)

theorem capWindow_count (he : 0 < E) (hd : 0 < d) (ha : 0 < δ) :
    (δ*d)^2 ≤ 64 * (Fintype.card (CapGrid E d δ) : ℝ) * E^2 := by
  have h := (div_le_iff₀ (by positivity : 0 < 8*E)).mp (Nat.le_ceil (δ*d/(8*E)))
  simp only [CapGrid,CapIndex,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
  refine (pow_le_pow_left₀ (by positivity) h 2).trans_eq ?_
  ring

theorem cap_average (μ : Measure (ℝ × Spatial)) [IsFiniteMeasure μ]
    {B ε : ℝ} (he : 0 < E) (he' : E ≤ 1) (hd : 0 < d) (ha : 0 < δ) (hδ : δ ≤ 1/2)
    (h : ∀ i : CapGrid E d δ, B ≤ 2 * μ.real (capWindow i) + 2*ε*E^2) :
    B / E^2 ≤ 2*ε + 128*μ.real (coneStrip (2*E^2))/(δ*d)^2 := by
  have hx := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul,nsmul_eq_mul] at hx
  have hc := capWindow_count he hd ha
  have hp := capWindow_sum μ he he' hd hδ
  rw [← sub_le_iff_le_add',le_div_iff₀ (by positivity)]
  by_cases hb : 0 ≤ B/E^2-2*ε
  · refine (mul_le_mul_of_nonneg_left hc hb).trans ?_
    rw [show (B/E^2-2*ε)*(64*(Fintype.card (CapGrid E d δ):ℝ)*E^2) =
        64*((Fintype.card (CapGrid E d δ):ℝ)*B -
        (Fintype.card (CapGrid E d δ):ℝ)*(2*ε*E^2)) by field_simp]
    linarith
  · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hb) (sq_nonneg _)).trans
      (by positivity)

end XuGap
