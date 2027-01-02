import Su2Construction.DressGauge
import Su2Construction.DressConvergence

/-! Degree truncation on arbitrary presentations. Thus the operator
estimate holds for the infimum over all presentations, even ones with
cancellation between terms of higher degree. -/
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open MeasureTheory Filter Topology
namespace XuGap.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open ActualU1GaugeContinuityU01 ActualU1AdmittedPolarityU01 ActualU1SourceWellDefinedU01

set_option maxHeartbeats 900000
set_option maxRecDepth 4000

open OriginalMeasure WardGram
attribute [local instance] slot_nonzero
open OriginalMeasure.Occupied

variable {r : FixedRegulator} {μ : ℝ} {P Q : SourcePolynomial r} {s t : ℝ}

variable {d : ℕ} {A B : r.gaugeConfig → Op r.geometry.n} {b : ℝ}


theorem degreeAtMost.dress (hd : degreeAtMost r d P) (A : r.gaugeConfig → Op r.geometry.n) :
    degreeAtMost r d (dressSource r A P) := by
  intro U hu
  have he (p : Bra r.slots) :
      degreeCut r.slots d (ExteriorAlgebra.map (A U).vecMulLinear p) =
        ExteriorAlgebra.map (A U).vecMulLinear (degreeCut r.slots d p) := by
    induction p using blade_span
    · rename_i k f
      rw [lift_blade,cut_blade,cut_blade]
      split <;> simp [lift_blade]
    · rename_i z p ih
      rw [map_smul,map_smul,map_smul,map_smul,ih]
    · rename_i p q h g
      rw [map_add,map_add,map_add,map_add,h,g]
  change degreeCut _ d (ExteriorAlgebra.map (A U).vecMulLinear (P U)) = _
  rw [he]
  exact congrArg (ExteriorAlgebra.map (A U).vecMulLinear) (hd U hu)

theorem contracted_cost (h : MatrixBound r A 1) (hs : Presentation r μ P s) :
    Presentation r μ (dressSource r A P) s := by
  induction hs with
  | zero => rw [dressed_zero]; exact .zero
  | add _ _ ha hb => rw [dressed_add]; exact ha.add hb
  | agree he _ ih => exact ih.agree fun U hu => congrArg (ExteriorAlgebra.map (A U).vecMulLinear) (he U hu)
  | @word k c f C L hc hf hC hL bc bf =>
    have w : WordBounds r c f C L := ⟨hc,hf,hC,hL,bc,bf⟩
    rw [dressed_word,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,
      Fintype.card_fin,← mul_assoc]
    simpa only [one_pow,mul_one] using w.dress (μ:=μ) h

theorem difference_cut_cost (h : MatrixBound r A 1) (g : MatrixBound r B b)
    (he : MatrixBound r (A-B) (b-1)) (hs : Presentation r μ P s) (d : ℕ) :
    Presentation r μ (dressSource r A (cutSource r d P) - dressSource r B (cutSource r d P))
      ((b^d-1)*s) := by
  have hb : 1 ≤ b := sub_nonneg.mp he.nonneg
  induction hs with
  | zero =>
    rw [mul_zero,show cutSource r d 0 = 0 by funext U; simp [cutSource],
      dressed_zero,dressed_zero,sub_self]
    exact .zero
  | add _ _ ha hb =>
    rw [mul_add]
    refine (ha.add hb).agree fun U _ => ?_
    simp only [Pi.add_apply,Pi.sub_apply,dressSource,cutSource,map_add]
    abel
  | agree e _ ih =>
    exact ih.agree fun U hu => by simp only [Pi.sub_apply,dressSource,cutSource,e U hu]
  | @word k c f C L hc hf hC hL bc bf =>
    have w : WordBounds r c f C L := ⟨hc,hf,hC,hL,bc,bf⟩
    have h₀ := (Presentation.word (r:=r) (μ:=μ) c f C L hc hf hC hL bc bf).nonneg
    rw [cut_word]
    split
    · rename_i hk
      rw [dressed_word,dressed_word]
      have e := w.difference (μ:=μ) h g he
      rw [one_pow,mul_comm _ (b^k-1),mul_assoc C] at e
      refine e.weaken ?_
      rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin] at h₀ ⊢
      exact mul_le_mul_of_nonneg_right (sub_le_sub_right (pow_le_pow_right₀ hb hk) 1) h₀
    · rw [dressed_zero,dressed_zero,sub_self]
      exact Presentation.zero.weaken (mul_nonneg (sub_nonneg.mpr (one_le_pow₀ hb)) h₀)

end XuGap.Su2Construction
end
