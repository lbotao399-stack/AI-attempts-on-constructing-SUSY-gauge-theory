import Su2Thermal.WilsonRange

open Thermal
set_option maxHeartbeats 1400000
set_option maxRecDepth 4400

/-! Rectangular adaptation of n1/research/overlap_adjoint_20261205/ConstructionKernel/Su2Construction/DressGauge.lean at c57c87469. -/
section
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open MeasureTheory Filter Topology
namespace Thermal.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open ActualU1GaugeContinuityU01 ActualU1AdmittedPolarityU01 ActualU1SourceWellDefinedU01
set_option maxHeartbeats 900000
set_option maxRecDepth 4000
open OriginalMeasure WardGram
attribute [local instance] slot_nonzero
open OriginalMeasure.Occupied
variable {r : FixedRegulator} {μ : ℝ} {P Q : SourcePolynomial r} {s t : ℝ}
open Torus
variable {n : Shape} {k : ℕ}
variable {d b l : ℕ} [NeZero l] {x y : CoverSite}
variable {a c : BoxScalar} {u v : BoxVector} {X Y : BoxTest}
open SeaRoots

theorem dressed_word (A : r.gaugeConfig → Op r.geometry.n) (c : r.gaugeConfig → ℂ)
    (f : r.gaugeConfig → Fin k → r.slots → ℂ) :
    dressSource r A (insertion r c f) = dressed r c f A := by
  funext U
  simp only [dressSource,dressed,insertion,map_smul,lift_blade,Matrix.vecMulLinear_apply]

theorem dressed_add (A : r.gaugeConfig → Op r.geometry.n) (P Q : SourcePolynomial r) :
    dressSource r A (P+Q) = dressSource r A P + dressSource r A Q := by
  funext U
  simp only [dressSource,Pi.add_apply,map_add]

theorem dressed_mul (A : r.gaugeConfig → Op r.geometry.n) (P Q : SourcePolynomial r) :
    dressSource r A (P*Q) = dressSource r A P * dressSource r A Q := by
  funext U
  simp only [dressSource,Pi.mul_apply,map_mul]

theorem dressed_zero (A : r.gaugeConfig → Op r.geometry.n) :
    dressSource r A 0 = 0 := by
  funext U
  simp only [dressSource,Pi.zero_apply,map_zero]

theorem turn_polynomial (g : Frames n) (U : Config n) (k : ℕ) :
    turn g (partialOverlap k U) = partialOverlap k (SeaRoots.gauge g U) := by
  have pow_turn (A : Op n) (j : ℕ) : turn g (A^j) = (turn g A)^j := by
    induction j with
    | zero => rw [pow_zero,pow_zero,turn_one]
    | succ j ih => rw [pow_succ,map_mul,ih,pow_succ]
  simp only [partialOverlap,slack,chir,map_smul,map_add,turn_one,map_mul,turn_spin,
    map_sum,pow_turn,map_sub,turn_wilson]

theorem invariantSource.dress {A : r.gaugeConfig → Op r.geometry.n} (h : invariantSource r P)
    (ha : ∀ g U, turn g (A U) = A (SeaRoots.gauge g U)) :
    invariantSource r (dressSource r A P) := by
  intro g U hu
  rw [dressSource,dressSource,h g U hu]
  have he : star (frame g) * A (SeaRoots.gauge g U) = A U * star (frame g) := by
    rw [← ha]
    change star (frame g) * (frame g * A U * star (frame g)) = _
    rw [← mul_assoc,← mul_assoc,cancel_left,one_mul]
  generalize P U = p
  induction p using ExteriorAlgebra.induction with
  | algebraMap => simp
  | ι v =>
    simp only [gaugeRow,ExteriorAlgebra.map_apply_ι,Matrix.vecMulLinear_apply,
      Matrix.vecMul_vecMul,he]
  | mul _ _ hp hq => rw [map_mul,map_mul,map_mul,map_mul,hp,hq]
  | add _ _ hp hq => rw [map_add,map_add,map_add,map_add,hp,hq]

theorem invariantSource.dressed_pair (h : invariantSource r P) (k : ℕ) :
    invariantSource r (dressSource r overlap P) ∧
    invariantSource r (dressSource r (partialOverlap k) P) :=
  ⟨h.dress turn_overlap,h.dress (fun g U => turn_polynomial g U k)⟩

theorem boxTest.dress (h : boxTest d X) {A : BoxMatrix} (ha : boxRange b A) :
    boxTest (d+b) (fun r => dressSource r (A r) (X r)) := by
  induction h with
  | zero =>
    simp only [Pi.zero_apply,dressed_zero]
    exact boxTest.zero
  | add _ _ hf hg =>
    simp only [Pi.add_apply,dressed_add]
    exact hf.add hg
  | word _ f hc hf =>
    simp only [dressed_word]
    exact box_dressed f hc hf ha

theorem boxTest.polynomial (h : boxTest d X) (k : ℕ) :
    boxTest (d+(1+2*k)) (fun r => dressSource r (partialOverlap k) (X r)) :=
  h.dress (boxRange.polynomial k)

end Thermal.Su2Construction
end
end

/-! Rectangular adaptation of n1/research/overlap_adjoint_20261205/ConstructionKernel/Su2Construction/DressCut.lean at c57c87469. -/
section
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open MeasureTheory Filter Topology
namespace Thermal.Su2Construction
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

end Thermal.Su2Construction
end
end

/-! Rectangular adaptation of n1/research/overlap_adjoint_20261205/ConstructionKernel/Su2Construction/DressNorm.lean at c57c87469. -/
section
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open MeasureTheory Filter Topology
namespace Thermal.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open ActualU1GaugeContinuityU01 ActualU1AdmittedPolarityU01 ActualU1SourceWellDefinedU01
set_option maxHeartbeats 900000
set_option maxRecDepth 4000
open OriginalMeasure WardGram
attribute [local instance] slot_nonzero
open OriginalMeasure.Occupied
variable {r : FixedRegulator} {μ : ℝ} {P Q : SourcePolynomial r} {s t : ℝ}
variable {d : ℕ} {A B : r.gaugeConfig → Op r.geometry.n} {b : ℝ}

theorem dress_contraction (h : finiteTest r μ P) :
    finiteTest r μ (dressSource r overlap P) ∧
    testNorm r μ (dressSource r overlap P) ≤ testNorm r μ P := by
  obtain ⟨s,hs⟩ := h
  refine ⟨⟨_,contracted_cost (overlap_bound r) hs⟩,?_⟩
  rw [← one_mul (testNorm r μ P)]
  apply le_test_mul ⟨s,hs⟩ zero_le_one
  intro t ht
  rw [one_mul]
  exact presentation_bounds (contracted_cost (overlap_bound r) ht)

theorem finiteTest.neg (h : finiteTest r μ P) : finiteTest r μ (-P) := by
  obtain ⟨_,a⟩ := h
  exact ⟨_,a.neg⟩

theorem test_neg (h : finiteTest r μ P) : testNorm r μ (-P) = testNorm r μ P := by
  simpa using test_smul h (-1)

theorem test_sub_le (h : finiteTest r μ P) (g : finiteTest r μ Q) :
    testNorm r μ (P-Q) ≤ testNorm r μ P + testNorm r μ Q := by
  rw [sub_eq_add_neg,← test_neg g]
  exact test_triangle h g.neg

theorem dress_difference (h : finiteTest r μ P) (hd : degreeAtMost r d P) (p : ℕ) :
    finiteTest r μ (dressSource r (partialOverlap p) P) ∧
    testNorm r μ (dressSource r overlap P - dressSource r (partialOverlap p) P) ≤
      ((1+256*(1023/1024:ℝ)^p)^d - 1) * testNorm r μ P ∧
    testNorm r μ (dressSource r (partialOverlap p) P) ≤
      (1+256*(1023/1024:ℝ)^p)^d * testNorm r μ P := by
  let b : ℝ := 1+256*(1023/1024:ℝ)^p
  let X := dressSource r overlap P
  let Y := dressSource r (partialOverlap p) P
  have he : MatrixBound r (overlap-partialOverlap p) (b-1) := by
    dsimp only [b]
    rw [add_sub_cancel_left]
    exact tail_bound r p
  have hc (s : ℝ) (hs : Presentation r μ P s) : Presentation r μ (X-Y) ((b^d-1)*s) := by
    refine (difference_cut_cost (overlap_bound r) (partial_bound r p) he hs d).agree ?_
    intro U hu
    simp only [X,Y,Pi.sub_apply,dressSource,hd U hu]
  have hn : 0 ≤ b^d-1 := sub_nonneg.mpr (one_le_pow₀ (sub_nonneg.mp he.nonneg))
  have hh : testNorm r μ (X-Y) ≤ (b^d-1)*testNorm r μ P :=
    le_test_mul h hn (fun s hs => presentation_bounds (hc s hs))
  have fg : finiteTest r μ (X-Y) := by
    obtain ⟨s,hs⟩ := h
    exact ⟨_,hc s hs⟩
  obtain ⟨fx,hx⟩ := dress_contraction h
  have hy : Y = X-(X-Y) := (sub_sub_cancel X Y).symm
  refine ⟨?_,hh,?_⟩
  · change finiteTest r μ Y
    rw [hy]
    exact fx.sub fg
  change testNorm r μ Y ≤ b^d * testNorm r μ P
  rw [hy]
  exact (test_sub_le fx fg).trans
    ((add_le_add hx hh).trans_eq (by ring))

theorem dress_chart_norm (hp : 0 < μ) (h : finiteTest r μ P)
    (hd : degreeAtMost r d P) (p : ℕ) (z : ℂ) (hz : ‖z‖ = 1) :
    testNorm r μ (chart r z (dressSource r overlap P) -
      chart r z (dressSource r (partialOverlap p) P)) ≤
    contactCost μ d * (((1+256*(1023/1024:ℝ)^p)^d - 1) * testNorm r μ P) :=
  (chart_difference hp z hz (dress_contraction h).1 (dress_difference h hd p).1
    (hd.dress _) (hd.dress _)).trans
      (mul_le_mul_of_nonneg_left (dress_difference h hd p).2.1 (cost_nonneg hp.le d))

end Thermal.Su2Construction
end
end

/-! Rectangular adaptation of n1/research/overlap_adjoint_20261205/ConstructionKernel/Su2Construction/DressUniform.lean at c57c87469. -/
section
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open MeasureTheory Filter Topology
namespace Thermal.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open ActualU1GaugeContinuityU01 ActualU1AdmittedPolarityU01 ActualU1SourceWellDefinedU01
set_option maxHeartbeats 900000
set_option maxRecDepth 4000
open OriginalMeasure WardGram
attribute [local instance] slot_nonzero
open OriginalMeasure.Occupied
variable {r : FixedRegulator} {μ : ℝ} {P Q : SourcePolynomial r} {s t : ℝ}
variable {d : ℕ} {A B : r.gaugeConfig → Op r.geometry.n} {b : ℝ}

theorem dress_polynomial_uniform (d : ℕ) (C : ℝ)
    (hp : 0 < μ) (ht : μ ≤ 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ p₀ : ℕ, ∀ p ≥ p₀, ∀ (r : FixedRegulator) (m : ℝ), μ ≤ m →
      ∀ (P : SourcePolynomial r), finiteTest r μ P → degreeAtMost r d P →
      testNorm r μ P ≤ C →
      let X := dressSource r overlap P
      let Y := dressSource r (partialOverlap p) P
      finiteTest r μ X ∧ finiteTest r μ Y ∧
      testNorm r μ (X-Y) < ε ∧
      (∀ S : Set r.gaugeConfig, ‖testIntegral r m X S - testIntegral r m Y S‖ < ε) ∧
      (∀ z : ℂ, ‖z‖ = 1 → testNorm r μ (chart r z X - chart r z Y) < ε) ∧
      ‖timePair r m X X - timePair r m Y Y‖ < ε ∧
      |max 0 (-(timePair r m X X).re) - max 0 (-(timePair r m Y Y).re)| < ε := by
  let u := fun p : ℕ => (1+256*(1023/1024:ℝ)^p)^d
  have hu : Tendsto u atTop (𝓝 1) := by
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one (r:=(1023/1024:ℝ))
      (by norm_num) (by norm_num)
    simpa only [mul_zero,add_zero,one_pow] using
      ((h.const_mul 256).const_add 1).pow d
  have ha : Tendsto (fun p => (u p-1)*C) atTop (𝓝 0) := by
    simpa only [sub_self,zero_mul] using (hu.sub_const 1).mul_const C
  have hc : Tendsto (fun p => contactCost μ d * ((u p-1)*C)) atTop (𝓝 0) := by
    simpa only [mul_zero] using ha.const_mul (contactCost μ d)
  have hv : Tendsto (fun p => (u p-1)*C*(C+u p*C)) atTop (𝓝 0) := by
    simpa only [zero_mul] using ha.mul ((hu.mul_const C).const_add C)
  obtain ⟨p₀,hp₀⟩ := eventually_atTop.1 (((ha.eventually (gt_mem_nhds hε)).and
    (hc.eventually (gt_mem_nhds hε))).and (hv.eventually (gt_mem_nhds hε)))
  refine ⟨p₀,fun p h r m hm P f hd hb => ?_⟩
  obtain ⟨⟨h₁,h₂⟩,h₃⟩ := hp₀ p h
  let X := dressSource r overlap P
  let Y := dressSource r (partialOverlap p) P
  obtain ⟨fx,hx⟩ := dress_contraction f
  obtain ⟨fy,he,hy⟩ := dress_difference f hd p
  have h₀ : 1 ≤ u p := one_le_pow₀ (le_add_of_nonneg_right (by positivity))
  have hh := mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr h₀)
  have e : testNorm r μ (X-Y) ≤ (u p-1)*C := he.trans hh
  have hx' : testNorm r μ X ≤ C := hx.trans hb
  have hy' : testNorm r μ Y ≤ u p*C :=
    hy.trans (mul_le_mul_of_nonneg_left hb (zero_le_one.trans h₀))
  have h₄ : testNorm r μ (X-Y) * (testNorm r μ X + testNorm r μ Y) < ε :=
    lt_of_le_of_lt (mul_le_mul e (add_le_add hx' hy')
      (add_nonneg (test_nonneg _ _ _) (test_nonneg _ _ _)) ((test_nonneg _ _ _).trans e)) h₃
  refine ⟨fx,fy,lt_of_le_of_lt e h₁,fun S => lt_of_le_of_lt
    ((integral_difference hp ht hm S fx fy).trans e) h₁,fun z hz =>
    lt_of_le_of_lt ((dress_chart_norm hp f hd p z hz).trans
      (mul_le_mul_of_nonneg_left hh (cost_nonneg hp.le _))) h₂,?_,
    lt_of_le_of_lt (defect_difference hp ht hm fx fy) h₄⟩
  rw [mul_add,mul_comm (testNorm r μ (X-Y)) (testNorm r μ Y)] at h₄
  exact lt_of_le_of_lt (pair_difference hp ht hm fx fx fy fy) h₄

end Thermal.Su2Construction
end
end
