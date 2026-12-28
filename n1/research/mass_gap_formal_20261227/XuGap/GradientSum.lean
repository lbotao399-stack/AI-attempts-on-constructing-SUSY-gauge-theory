import XuGap.GradientLimit

/-!
# Norm summation of the intermediate intervals

The weak identity from local stress normalization identifies the norm
sum. The high estimate uses a separate positive time transfer on every
interval. The constants have no dependence on the interval number.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable {H ι L : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Group L] [TopologicalSpace L] {S : JointSpectrum H}
  (X : ContinuumSector S L ι)


omit [CompleteSpace H] in
theorem sum_by_weak (F : ℕ → H →L[ℂ] H) (A G : H →L[ℂ] H)
    (hs : Summable F)
    (w : ∀ u v : H, Tendsto (fun n => ⟪u,(A + ∑ k ∈ Finset.range n, F k) v⟫_ℂ)
      atTop (𝓝 ⟪u,G v⟫_ℂ)) :
    G = A + ∑' k, F k := by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro u
  have h := hs.hasSum.tendsto_sum_nat.const_add A
  have hv := ((ContinuousLinearMap.apply ℂ H v).continuous.tendsto _).comp h
  exact tendsto_nhds_unique (w u v) ((tendsto_const_nhds (x := u)).inner (𝕜 := ℂ) hv)

variable (i : TripleIndex → ι) (j : HookIdx) (p : TripleIndex)
  {e b d r K M : ℝ} {m k : ℕ}

theorem ContinuumSector.bracket_low_bound (b d r : ℝ)
    (hm : ∀ q, ‖X.tensorFamily i q b‖ ≤ M) :
    ‖X.lowBracket i j p b d r‖ ≤ 2 * chargeCost j 0 * r^4 * (M*M) := by
  have hl := X.low_charge_block i j b d r hm
  have ht := X.pointLeg_bounded i p (hm p) d
  exact low_intermediate hl hl ht ht

theorem ContinuumSector.bracket_piece_bound
    (w : DyadicGrowth (X.tensorFamily i) K m)
    (hd : 0 ≤ d) (h : d < b) (hb : b ≤ e) (he : e ≤ 1)
    (hr : 0 < r) (hk : 2*m < k) (n : ℕ) :
    ‖X.bracketPieces i j p e b d r n‖ ≤
      2 * chargeCost j k * r^4 * (K*e^5 * (K*e^5)) / (r*(b-d))^k * (1/2:ℝ)^n := by
  obtain ⟨_,ha,_⟩ := slabEdge_range hd h hb n
  have he' := (hd.trans_lt h).trans_le hb
  have hl := X.piece_bound i j w hd h hb he r n
  have ht := X.highLeg_bounded i p ha (w.2 e he' he n p) d
  exact high_intermediate n hl hl ht ht hr (mul_nonneg w.1 (by positivity)) (sub_pos.mpr h)
    (chargeCost_nonneg j k) hk

theorem ContinuumSector.bracket_estimate (W : StressSystem X.fields i)
    (hi : ∀ q, X.fields.conjugate (i q) = i q)
    (w : DyadicGrowth (X.tensorFamily i) K m)
    (hd : 0 ≤ d) (h : d < b) (hb : b ≤ e) (he : e ≤ 1)
    (hr : 1 < r) (hk : 2*m < k) (hm : ∀ q, ‖X.tensorFamily i q b‖ ≤ M) :
    ‖X.tensorGrad i (j,p) d‖ ≤ 2 * chargeCost j 0 * r^4 * (M*M) +
      4 * chargeCost j k * r^4 * (K*e^5 * (K*e^5)) / (r*(b-d))^k := by
  let B := 2 * chargeCost j k * r^4 * (K*e^5 * (K*e^5)) / (r*(b-d))^k
  have hr' := zero_lt_one.trans hr
  have ht := X.bracket_piece_bound i j p w hd h hb he hr' hk
  have hs := Summable.of_norm_bounded _ (half_sum B).summable ht
  have hw (u v : H) := X.bracket_limit i j p W hi hd h hb hr u v
  have heq := sum_by_weak _ (X.lowBracket i j p b d r) (X.tensorGrad i (j,p) d) hs
    (fun u v => (hw u v).congr' (Eventually.of_forall fun n => by
      rw [← X.bracket_sum i j p hd h hb hr' n]))
  rw [heq]
  refine (norm_add_le _ _).trans ((add_le_add (X.bracket_low_bound i j p b d r hm)
    (hs.hasSum.norm_le_of_bounded (half_sum B) ht)).trans_eq ?_)
  unfold B
  ring

#print axioms XuGap.sum_by_weak
#print axioms XuGap.ContinuumSector.bracket_low_bound
#print axioms XuGap.ContinuumSector.bracket_piece_bound
#print axioms XuGap.ContinuumSector.bracket_estimate

end XuGap
