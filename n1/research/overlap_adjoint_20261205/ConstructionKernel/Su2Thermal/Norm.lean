import Su2Thermal.Bounds

open Thermal
set_option maxHeartbeats 1400000
set_option maxRecDepth 4400

/-! Rectangular adaptation of n1/research/overlap_adjoint_20261205/ConstructionKernel/Su2Construction/TestProducts.lean at c57c87469. -/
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

theorem Presentation.nonneg (h : Presentation r μ P s) : 0 ≤ s := by
  induction h with
  | zero => exact le_rfl
  | word _ _ _ _ _ _ hC hL _ _ =>
    exact mul_nonneg hC (Finset.prod_nonneg fun j _ => mul_nonneg (Real.sqrt_nonneg _) (hL j))
  | add _ _ hp hq => exact add_nonneg hp hq
  | agree _ _ hp => exact hp

theorem Presentation.words {k l : ℕ} (c d : r.gaugeConfig → ℂ)
    (f : r.gaugeConfig → Fin k → r.slots → ℂ) (g : r.gaugeConfig → Fin l → r.slots → ℂ)
    (C D : ℝ) (L : Fin k → ℝ) (K : Fin l → ℝ)
    (hc : Measurable c) (hf : Measurable f) (hC : 0 ≤ C) (hL : ∀ i, 0 ≤ L i)
    (bc : ∀ U, gaugeDensity r.beta U ≠ 0 → ‖c U‖ ≤ C)
    (bf : ∀ U, gaugeDensity r.beta U ≠ 0 → ∀ i, len (f U i) ≤ L i)
    (hd : Measurable d) (hg : Measurable g) (hD : 0 ≤ D) (hK : ∀ i, 0 ≤ K i)
    (bd : ∀ U, gaugeDensity r.beta U ≠ 0 → ‖d U‖ ≤ D)
    (bg : ∀ U, gaugeDensity r.beta U ≠ 0 → ∀ i, len (g U i) ≤ K i) :
    Presentation r μ (insertion r c f * insertion r d g)
      ((C * ∏ j, (Real.sqrt μ⁻¹ * L j)) * (D * ∏ j, (Real.sqrt μ⁻¹ * K j))) := by
  let a := fun U => Fin.append (f U) (g U)
  have ha : Measurable a := by
    refine measurable_pi_iff.mpr fun i => ?_
    cases i using Fin.addCases with
    | left i => simpa only [a,Fin.append_left] using measurable_pi_iff.mp hf i
    | right i => simpa only [a,Fin.append_right] using measurable_pi_iff.mp hg i
  have hh : ∀ i, 0 ≤ Fin.append L K i := by
    intro i
    cases i using Fin.addCases with
    | left i => simpa only [Fin.append_left] using hL i
    | right i => simpa only [Fin.append_right] using hK i
  have hb : ∀ U, gaugeDensity r.beta U ≠ 0 → ∀ i, len (a U i) ≤ Fin.append L K i := by
    intro U hU i
    cases i using Fin.addCases with
    | left i => simpa only [a, Fin.append_left] using bf U hU i
    | right i => simpa only [a, Fin.append_right] using bg U hU i
  have h := Presentation.word (r := r) (μ := μ) (c * d) a (C * D) (Fin.append L K)
    (hc.mul hd) ha (mul_nonneg hC hD) hh (fun U hU => by
      rw [Pi.mul_apply,norm_mul]
      exact mul_le_mul (bc U hU) (bd U hU) (norm_nonneg _) hC) hb
  rw [Fin.prod_univ_add] at h
  simp only [Fin.append_left,Fin.append_right] at h
  rw [mul_mul_mul_comm C _ D]
  exact h.agree fun U _ => by
    simp only [insertion,a,Pi.mul_apply,blade_append,smul_mul_assoc,mul_smul_comm,smul_smul]
    rw [mul_comm (c U)]

theorem Presentation.mul (h : Presentation r μ P s) (h' : Presentation r μ Q t) :
    Presentation r μ (P * Q) (s * t) := by
  induction h with
  | zero => simpa using (Presentation.zero (r := r) (μ := μ))
  | add _ _ hp hq => rw [add_mul,add_mul]; exact hp.add hq
  | agree ha _ hP => exact hP.agree fun U hu => by simp only [Pi.mul_apply,ha U hu]
  | word c f C L hc hf hC hL bc bf =>
    induction h' with
    | zero => simpa using (Presentation.zero (r := r) (μ := μ))
    | add _ _ hp hq => rw [mul_add,mul_add]; exact hp.add hq
    | agree ha _ hP => exact hP.agree fun U hu => by simp only [Pi.mul_apply,ha U hu]
    | word d g D K hd hg hD hK bd bg =>
      exact words c d f g C D L K hc hf hC hL bc bf hd hg hD hK bd bg

theorem Presentation.unit (r : FixedRegulator) (μ : ℝ) :
    Presentation r μ 1 1 := by
  have h := Presentation.word (r := r) (μ := μ) (fun _ => 1)
    (fun _ (_ : Fin 0) => 0) 1 (fun _ => 0) measurable_const measurable_const
    zero_le_one (fun i => le_rfl) (fun U _ => (norm_one).le) (fun U _ i => Fin.elim0 i)
  simp only [Finset.univ_eq_empty,Finset.prod_empty,mul_one] at h
  exact h.agree fun U _ => by simp [insertion,blade,ExteriorAlgebra.ιMulti_apply]

theorem Presentation.smul (h : Presentation r μ P s) (z : ℂ) :
    Presentation r μ (z • P) (‖z‖ * s) := by
  induction h with
  | zero => simp only [smul_zero,mul_zero]; exact .zero
  | add _ _ hp hq => rw [smul_add,mul_add]; exact hp.add hq
  | agree ha _ hP => exact hP.agree fun U hu => by simp only [Pi.smul_apply,ha U hu]
  | word c f C L hc hf hC hL bc bf =>
    rw [← mul_assoc]
    refine (Presentation.word (r := r) (μ := μ) (fun U => z * c U) f (‖z‖ * C) L
      (measurable_const.mul hc) hf (mul_nonneg (norm_nonneg _) hC) hL ?_ bf).agree ?_
    · intro U hu
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (bc U hu) (norm_nonneg _)
    · intro U _
      simp only [Pi.smul_apply,insertion,smul_smul]

end Thermal.Su2Construction
end
end

/-! Rectangular adaptation of n1/research/overlap_adjoint_20261205/ConstructionKernel/Su2Construction/TestNorm.lean at c57c87469. -/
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

theorem presentation_bounds (h : Presentation r μ P s) : testNorm r μ P ≤ s :=
  csInf_le ⟨0, fun _ hh => Presentation.nonneg hh⟩ h

theorem test_nonneg (r : FixedRegulator) (μ : ℝ) (P : SourcePolynomial r) : 0 ≤ testNorm r μ P :=
  Real.sInf_nonneg fun _ h => Presentation.nonneg h

theorem test_congr (h : sameSource r P Q) : testNorm r μ P = testNorm r μ Q := by
  unfold testNorm
  congr 1
  exact Set.ext fun s => ⟨fun hp => Presentation.agree h hp,
    fun hq => Presentation.agree (fun U hu => (h U hu).symm) hq⟩

theorem test_zero (r : FixedRegulator) (μ : ℝ) : testNorm r μ 0 = 0 :=
  le_antisymm (presentation_bounds .zero) (test_nonneg r μ 0)

theorem le_test_mul (h : finiteTest r μ P) {K v : ℝ} (hk : 0 ≤ K)
    (hv : ∀ s, Presentation r μ P s → v ≤ K * s) : v ≤ K * testNorm r μ P := by
  rcases hk.eq_or_lt with he|hp
  · obtain ⟨s, hs⟩ := h
    simpa only [← he,zero_mul] using hv s hs
  rw [← div_le_iff₀' hp]
  exact le_csInf h fun s hs => (div_le_iff₀' hp).mpr (hv s hs)

theorem finiteTest.add (h : finiteTest r μ P) (g : finiteTest r μ Q) :
    finiteTest r μ (P + Q) := by
  obtain ⟨_,hp⟩ := h
  obtain ⟨_,hq⟩ := g
  exact ⟨_,hp.add hq⟩

theorem finiteTest.mul (h : finiteTest r μ P) (g : finiteTest r μ Q) :
    finiteTest r μ (P * Q) := by
  obtain ⟨_,hp⟩ := h
  obtain ⟨_,hq⟩ := g
  exact ⟨_,hp.mul hq⟩

theorem finiteTest.smul (h : finiteTest r μ P) (z : ℂ) :
    finiteTest r μ (z • P) := by
  obtain ⟨_,hp⟩ := h
  exact ⟨_,hp.smul z⟩

theorem test_triangle (h : finiteTest r μ P) (g : finiteTest r μ Q) :
    testNorm r μ (P + Q) ≤ testNorm r μ P + testNorm r μ Q := by
  refine sub_le_iff_le_add.mp (le_csInf h fun s hs => sub_le_iff_le_add.mpr ?_)
  exact sub_le_iff_le_add'.mp (le_csInf g fun t ht =>
    sub_le_iff_le_add'.mpr (presentation_bounds (Presentation.add hs ht)))

theorem test_mul (h : finiteTest r μ P) (g : finiteTest r μ Q) :
    testNorm r μ (P * Q) ≤ testNorm r μ P * testNorm r μ Q := by
  refine le_test_mul g (test_nonneg _ _ _) fun t ht => ?_
  rw [mul_comm]
  exact le_test_mul h ht.nonneg fun s hs => by rw [mul_comm]; exact presentation_bounds (hs.mul ht)

theorem test_smul_le (h : finiteTest r μ P) (z : ℂ) :
    testNorm r μ (z • P) ≤ ‖z‖ * testNorm r μ P :=
  le_test_mul h (norm_nonneg _) fun _ hs => presentation_bounds (hs.smul z)

theorem test_smul (h : finiteTest r μ P) (z : ℂ) :
    testNorm r μ (z • P) = ‖z‖ * testNorm r μ P := by
  by_cases hz : z = 0
  · simp [hz,test_zero]
  have a := test_smul_le (h.smul z) z⁻¹
  rw [inv_smul_smul₀ hz,norm_inv] at a
  exact le_antisymm (test_smul_le h z) ((le_inv_mul_iff₀ (norm_pos_iff.mpr hz)).mp a)

end Thermal.Su2Construction
end
end

/-! Rectangular adaptation of n1/research/overlap_adjoint_20261205/ConstructionKernel/Su2Construction/TestSums.lean at c57c87469. -/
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

theorem Presentation.sum {J : Type} (I : Finset J) (F : J → SourcePolynomial r) (c : J → ℝ)
    (h : ∀ i ∈ I, Presentation r μ (F i) (c i)) :
    Presentation r μ (∑ i ∈ I, F i) (∑ i ∈ I, c i) := by
  classical
  induction I using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.sum_empty]; exact .zero
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha,Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem Presentation.weaken (h : Presentation r μ P s) (ht : s ≤ t) : Presentation r μ P t := by
  have hz := Presentation.word (r := r) (μ := μ) (fun _ => 0)
    (fun _ (_ : Fin 0) => 0) (t-s) (fun _ => 0) measurable_const measurable_const
    (sub_nonneg.mpr ht) (fun _ => le_rfl) (fun _ _ => by rw [norm_zero]; exact sub_nonneg.mpr ht)
    (fun _ _ i => Fin.elim0 i)
  have he := h.add hz
  simp only [Finset.univ_eq_empty,Finset.prod_empty,mul_one] at he
  rw [show s+(t-s)=t by ring] at he
  exact he.agree fun U _ => by simp [insertion]

theorem Presentation.neg (h : Presentation r μ P s) : Presentation r μ (-P) s := by
  simpa using h.smul (-1)

theorem Presentation.sub (h : Presentation r μ P s) (g : Presentation r μ Q t) :
    Presentation r μ (P-Q) (s+t) := by
  rw [sub_eq_add_neg]
  exact h.add g.neg

theorem Presentation.letter (f : SourceRow r) (L : ℝ) (hf : Measurable f)
    (hL : 0 ≤ L) (bf : ∀ U, gaugeDensity r.beta U ≠ 0 → len (f U) ≤ L) :
    Presentation r μ (fun U => gen (f U)) (Real.sqrt μ⁻¹ * L) := by
  have h := Presentation.word (r := r) (μ := μ) (fun _ => 1) (fun U (_ : Fin 1) => f U) 1
    (fun _ => L) measurable_const (measurable_pi_iff.mpr fun _ => hf) zero_le_one (fun _ => hL)
    (fun _ _ => norm_one.le) (fun U ha _ => bf U ha)
  rw [Fin.prod_univ_one,one_mul] at h
  exact h.agree fun U _ => by simp [insertion,blade,ExteriorAlgebra.ιMulti_apply,gen]

theorem test_sum {J : Type} (I : Finset J) (F : J → SourcePolynomial r)
    (h : ∀ i ∈ I, finiteTest r μ (F i)) :
    finiteTest r μ (∑ i ∈ I, F i) ∧
      testNorm r μ (∑ i ∈ I, F i) ≤ ∑ i ∈ I, testNorm r μ (F i) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty,test_zero]
    exact ⟨⟨0,.zero⟩,le_rfl⟩
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha,Finset.sum_insert ha]
    obtain ⟨hf,hg⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have hh := h a (Finset.mem_insert_self _ _)
    exact ⟨hh.add hf,(test_triangle hh hf).trans (add_le_add le_rfl hg)⟩

end Thermal.Su2Construction
end
end

/-! Rectangular adaptation of n1/research/overlap_adjoint_20261205/ConstructionKernel/Su2Construction/TestSeparation.lean at c57c87469. -/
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
section
variable {I : Type} [Fintype I] {k : ℕ}
end

theorem test_separates (h : finiteTest r μ P) (hp : 0 < μ) (ht : μ ≤ 1) :
    testNorm r μ P = 0 ↔ sameSource r P 0 := by
  refine ⟨fun he U hu => ?_,fun ha => (test_congr ha).trans (test_zero _ _)⟩
  change P U = 0
  refine (Module.forall_dual_apply_eq_zero_iff ℂ _).mp fun φ => ?_
  obtain ⟨K,hk,hd⟩ := dual_bound φ
  suffices hb : ‖φ (P U)‖ ≤ K * testNorm r μ P by
    rw [he,mul_zero] at hb
    exact norm_eq_zero.mp (le_antisymm hb (norm_nonneg _))
  refine le_test_mul h hk fun s hs => ?_
  clear h he
  induction hs with
  | zero => simp
  | agree h _ ih => rw [← h U hu]; exact ih
  | add _ _ ha hb =>
    rw [Pi.add_apply,map_add,mul_add]
    exact (norm_add_le _ _).trans (add_le_add ha hb)
  | word c f C L _ _ hC hL bc bf =>
    rw [insertion,map_smul,norm_smul,mul_left_comm K]
    refine mul_le_mul (bc U hu) ((hd _ _).trans ?_) (norm_nonneg _) hC
    refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod (fun _ _ => len_nonneg _) ?_) hk
    exact fun j _ => (bf U hu j).trans (le_mul_of_one_le_left (hL j)
      (Real.one_le_sqrt.mpr ((one_le_inv₀ hp).mpr ht)))

end Thermal.Su2Construction
end
end
