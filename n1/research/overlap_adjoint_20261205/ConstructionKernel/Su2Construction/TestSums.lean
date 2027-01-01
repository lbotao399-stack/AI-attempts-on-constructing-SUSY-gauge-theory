import Su2Construction.TestNorm

/-! Finite sums and the unused part of an upper bound. -/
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

end XuGap.Su2Construction
end
