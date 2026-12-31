import TargetReconstruction.Statements.AuxiliarySplit
import AuxBoundary.ReflectedFineHaar
import Mathlib.Probability.Independence.Basic

namespace TargetReconstruction.Step05
open Paper MeasureTheory AuxBoundary Filter ProbabilityTheory
open scoped ComplexOrder Topology
noncomputable section

namespace Haar

variable {N : ℕ+}

/-- The time reflection agrees with the axis-3 reflection on oriented links. -/
lemma mirror_eq (U : GaugeField (N*2)) :
    mirrorLinks U = reflectGauge (N := N) 3 U := by
  have hs (x : FineSite N) : mirrorSite x = reflectSite 3 x := by
    funext i
    by_cases h : i = 3 <;> simp [mirrorSite, reflectSite, h]
  funext e
  by_cases h : e.2 = 3 <;>
    simp [mirrorLinks, reflectGauge, reflectLink, h, hs, reflectSite_shift_normal]

/-- A past link lies in the negative slab or on the common boundary. -/
lemma past_tag (e : FineLink N) (he : PastLink e) : linkTag 3 e ≠ .plus := by
  have hn : N.val < (N*2 : ℕ+).val := by
    change N.val < N.val * 2
    have := N.pos
    omega
  have ht : (N*2 : ℕ+).val / 2 = N.val := by
    change N.val * 2 / 2 = N.val
    omega
  have hseam (h : e.1 3 = (N.val : ZMod (N*2 : ℕ+).val)) : (e.1 3).val = N.val := by
    rw [h, ZMod.val_natCast_of_lt hn]
  by_cases hlt : (e.1 3).val < N.val
  · have hv : (e.1 3).valMinAbs = ((e.1 3).val : ℤ) := by
      rw [ZMod.valMinAbs_def_pos, ht, if_pos hlt.le]
    by_cases h : e.2 = 3
    · rw [PastLink, if_pos h, hv] at he
      rcases he with hneg | hs
      · omega
      · exact (hlt.ne (hseam hs)).elim
    · rw [PastLink, if_neg h, hv] at he
      have hz : (e.1 3).val = 0 := by
        rcases he with hle | hs
        · omega
        · exact (hlt.ne (hseam hs)).elim
      rw [linkTag, if_neg h, tangentTag, if_pos (Or.inl hz)]
      decide
  · rw [linkTag, tangentTag, normalTag, if_neg hlt]
    split_ifs <;> decide

/-- At fixed boundary, the second half determines all past links. -/
lemma merge_past (G : BField N 3) (x x' : PField N 3) (y : MField N 3)
    (e : FineLink N) (he : PastLink e) : merge G x y e = merge G x' y e := by
  cases h : linkTag 3 e with
  | boundary => simp only [merge_boundary _ _ _ _ h]
  | plus => exact (past_tag e he h).elim
  | minus => simp only [merge_minus _ _ _ _ h]

/-- The two reflected copies of any family satisfy the prescribed gluing. -/
lemma glued_merge (G : BField N 3) {k : ℕ} (ξ : Fin k → PField N 3) :
    Glued (fun i j => merge G (ξ i) (reflectHalf N 3 (ξ j)))
      (fun j => merge G 1 (reflectHalf N 3 (ξ j))) := by
  intro i j e he
  rw [mirror_eq, reflect_merge]
  exact ⟨merge_past _ _ _ _ _ he, merge_past _ _ _ _ _ he⟩

/-- The diagonal contribution vanishes after normalization by the sample size squared. -/
lemma remove_diagonal (I D : ℂ) (h : ∀ k : ℕ, 0 ≤ (k : ℂ) * (k * I + (D - I))) :
    0 ≤ I := by
  have ht : Tendsto (fun n : ℕ => I + 1 / ((n : ℂ) + 1) * (D - I)) atTop (𝓝 I) := by
    simpa using tendsto_const_nhds (x := I) |>.add
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℂ)).mul_const (D - I))
  apply ge_of_tendsto ht
  filter_upwards with n
  have hp : 0 ≤ ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) := Complex.zero_le_real.mpr (by positivity)
  push_cast at hp
  have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hm := mul_nonneg (mul_nonneg hp hp) (h (n+1))
  push_cast at hm
  convert hm using 1
  field_simp

variable {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

/-- Two distinct coordinates of a product sample have product law. -/
lemma pair_law {k : ℕ} {i j : Fin k} (h : i ≠ j) :
    (Measure.pi (fun _ : Fin k => μ)).map (fun ξ => (ξ i, ξ j)) = μ.prod μ := by
  have hi := measurePreserving_eval (fun _ : Fin k => μ) i
  have hj := measurePreserving_eval (fun _ : Fin k => μ) j
  have hind : iIndepFun (fun i : Fin k => Function.eval (β := fun _ => X) i)
      (Measure.pi (fun _ : Fin k => μ)) :=
    iIndepFun_pi (μ := fun _ : Fin k => μ) (X := fun _ => id) (fun _ => aemeasurable_id)
  exact ((hind.indepFun h).map_prod_eq_prod_map_map hi.measurable.aemeasurable
    hj.measurable.aemeasurable).trans (by rw [hi.map_eq, hj.map_eq])

/-- A bounded measurable kernel with nonnegative finite sums has nonnegative integral. -/
lemma integral_kernel (K : X × X → ℂ) (hK : Measurable K)
    (C : ℝ) (hC : ∀ z, ‖K z‖ ≤ C)
    (hs : ∀ k : ℕ, ∀ ξ : Fin k → X, 0 ≤ ∑ i, ∑ j, K (ξ i, ξ j)) :
    0 ≤ ∫ x, ∫ y, K (x, y) ∂μ ∂μ := by
  have hint : Integrable K (μ.prod μ) :=
    Integrable.of_bound hK.aestronglyMeasurable C (Eventually.of_forall hC)
  rw [← integral_prod K hint]
  let I := ∫ z, K z ∂μ.prod μ
  let D := ∫ x, K (x, x) ∂μ
  apply remove_diagonal I D
  intro k
  let ν := Measure.pi (fun _ : Fin k => μ)
  have hpair (i j : Fin k) : Integrable (fun ξ => K (ξ i, ξ j)) ν :=
    Integrable.of_bound (hK.comp ((measurable_pi_apply i).prodMk
      (measurable_pi_apply j))).aestronglyMeasurable C
      (Eventually.of_forall fun ξ => hC (ξ i, ξ j))
  have he (i j : Fin k) :
      (∫ ξ, K (ξ i, ξ j) ∂ν) = I + if i = j then D - I else 0 := by
    by_cases hij : i = j
    · subst j
      rw [if_pos rfl, add_sub_cancel]
      have hdiag : Measurable (fun x => K (x, x)) :=
        hK.comp (measurable_id.prodMk measurable_id)
      have hi := measurePreserving_eval (fun _ : Fin k => μ) i
      exact (integral_map hi.measurable.aemeasurable hdiag.aestronglyMeasurable).symm.trans
        (by rw [hi.map_eq])
    · rw [if_neg hij, add_zero]
      have hm : Measurable (fun ξ : Fin k → X => (ξ i, ξ j)) :=
        (measurable_pi_apply i).prodMk (measurable_pi_apply j)
      exact (integral_map (μ := ν) hm.aemeasurable hK.aestronglyMeasurable).symm.trans
        (by unfold ν; rw [pair_law μ hij])
  have hp : 0 ≤ ∫ ξ, ∑ i, ∑ j, K (ξ i, ξ j) ∂ν := integral_nonneg (hs k)
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hpair i j))] at hp
  simp_rw [integral_finsetSum _ (fun j _ => hpair _ j), he, Finset.sum_add_distrib] at hp
  simpa [Finset.sum_ite_eq, nsmul_eq_mul, mul_add, mul_sub] using hp

/-- On the compact gauge space the weighted observable is measurable and bounded. -/
lemma weighted_bound (β : ℝ) {c : SU2 → ℝ} (hc : IsCutoff c)
    {f : GaugeField (N*2) → ℂ} (hf : Measurable f) (hb : ∃ C, ∀ U, ‖f U‖ ≤ C) :
    Measurable (fun U => (wilsonWeight β c U : ℂ) * f U) ∧
      ∃ C, ∀ U, ‖(wilsonWeight β c U : ℂ) * f U‖ ≤ C := by
  have hw : Continuous (fun U : GaugeField (N*2) => (wilsonWeight β c U : ℂ)) := by
    simp_rw [wilson_factor 3]
    exact Complex.continuous_ofReal.comp
      (((slabWeight_continuous 3 .boundary β hc).mul
        (slabWeight_continuous 3 .plus β hc)).mul (slabWeight_continuous 3 .minus β hc))
  obtain ⟨C, hC⟩ := hb
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hw.continuousOn
  refine ⟨hw.measurable.mul hf, B * C, fun U => ?_⟩
  rw [norm_mul]
  exact mul_le_mul (hB U (Set.mem_univ U)) (hC U) (norm_nonneg _)
    ((norm_nonneg _).trans (hB U (Set.mem_univ U)))

end Haar

open Haar in
theorem haarGram : HaarGram := by
  intro N β c f hc hf hb hgram
  obtain ⟨hm, C, hC⟩ := weighted_bound β hc hf hb
  have hint : Integrable (fun U => (wilsonWeight β c U : ℂ) * f U) (gaugeMeasure (N*2)) :=
    Integrable.of_bound hm.aestronglyMeasurable C (Eventually.of_forall hC)
  suffices hp : 0 ≤ ∫ U, (wilsonWeight β c U : ℂ) * f U ∂gaugeMeasure (N*2) from
    ⟨_, (Complex.nonneg_iff.mp hp).1, Complex.eq_re_of_ofReal_le (r := 0) hp⟩
  rw [integral_reflected_split 3 β hc f hint]
  apply integral_nonneg
  intro G
  let U : PField N 3 × PField N 3 → GaugeField (N*2) :=
    fun z => merge G z.1 (reflectHalf N 3 z.2)
  have hU : Measurable U :=
    (boundarySplit N 3).symm.measurable.comp (measurable_const.prodMk
      (measurable_fst.prodMk ((reflectHalf N 3).measurable.comp measurable_snd)))
  simp_rw [← Complex.ofReal_mul, ← wilson_reflected_factor β hc]
  apply integral_kernel (pHaar N 3) _ (hm.comp hU) C (fun z => hC (U z))
  intro k ξ
  obtain ⟨r, hr, he⟩ := hgram k _ _ (fun i => Wplus β c G (ξ i)) (glued_merge G ξ)
  have hpos := mul_nonneg (Complex.zero_le_real.mpr (W0_nonneg β c hc.nonneg G))
    (Complex.zero_le_real.mpr hr)
  rw [← he] at hpos
  simp only [Function.comp_apply, U, wilson_reflected_factor β hc, Complex.ofReal_mul]
  simpa only [Finset.mul_sum, mul_assoc] using hpos


end
end TargetReconstruction.Step05
