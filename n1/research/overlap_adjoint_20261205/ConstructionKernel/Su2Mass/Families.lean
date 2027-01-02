import Su2Mass.Convergence

/-! From individual row, spectator and counting bounds to the norm of a sum of mixed degrees. The rows may move with the links and need only be Borel. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 480000
set_option maxRecDepth 4400

variable {k d n : ℕ} {r : FixedRegulator} {m t u : ℝ}

theorem list_price {J : Type} (I : Finset J) (Q : J → ActualU1FiniteSourceRequest r)
    (c : J → r.gaugeConfig → ℂ) {K : ℝ} {q L : ℕ} (hK : 1 ≤ K)
    (hi : (I.card:ℝ) ≤ K * (r.geometry.n:ℝ)^q)
    (h : ∀ i ∈ I, (Q i).degree ≤ L ∧ Measurable (c i) ∧ Measurable (Q i).rows ∧
      ∀ U, gaugeDensity r.beta U ≠ 0 →
        ‖c i U‖ ≤ K * (r.geometry.n:ℝ)^q ∧
        ∀ j, len ((Q i).rows U j) ≤ K * (r.geometry.n:ℝ)^q) :
    finiteTest r 1 (∑ i ∈ I, insertion r (c i) (Q i).rows) ∧
    testNorm r 1 (∑ i ∈ I, insertion r (c i) (Q i).rows) ≤
      K^(L+2) * (r.geometry.n:ℝ)^(q*(L+2)) := by
  let B := K * (r.geometry.n:ℝ)^q
  have hB : 1 ≤ B := one_le_mul_of_one_le_of_one_le hK (one_le_pow₀ (mesh_one r))
  have hp := zero_le_one.trans hB
  have ht : ∀ i ∈ I, Presentation r 1 (insertion r (c i) (Q i).rows) (B^((Q i).degree+1)) := by
    intro i hii
    obtain ⟨_,hc,hf,hb⟩ := h i hii
    have hw := Presentation.word (r:=r) (μ:=1) (c i) (Q i).rows B (fun _ => B)
      hc hf hp (fun _ => hp) (fun U ha => (hb U ha).1) (fun U ha => (hb U ha).2)
    simpa only [inv_one,Real.sqrt_one,one_mul,Finset.prod_const,Finset.card_univ,
      Fintype.card_fin,pow_succ'] using hw
  have ht' := Presentation.sum I _ _ ht
  refine ⟨⟨_,ht'⟩,(presentation_bounds ht').trans ?_⟩
  apply le_trans (Finset.sum_le_card_nsmul I _ (B^(L+1)) (fun i hii =>
    pow_le_pow_right₀ hB (Nat.succ_le_succ (h i hii).1)))
  rw [nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hi (pow_nonneg hp _)).trans_eq ?_
  rw [← pow_succ',mul_pow,pow_mul]

end XuGap.Su2Construction
end
