import Su2Construction.WindSum
import Su2Construction.TimeWord
import Su2Construction.TestSums

/-! Full integer time smearing. The operator bound is independent of
both the number of winding classes and the spatial volume. -/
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

open Torus
variable {n k : ℕ} [NeZero n]

variable {F : Fin k → SourcePolynomial r} {h g : (Fin k → ℤ) → ℂ}


theorem finite_smear {I : Type} [Fintype I] (a : I → ℂ) (t : I → Fin k → ℤ)
    (hF : ∀ j, finiteTest r μ (F j)) :
    finiteTest r μ (∑ i, a i • timeWord r F (t i)) ∧
      testNorm r μ (∑ i, a i • timeWord r F (t i)) ≤
        (∑ i, ‖a i‖) * ∏ j, testNorm r μ (F j) := by
  obtain ⟨hf,hb⟩ := test_sum Finset.univ (fun i => a i • timeWord r F (t i))
    (fun i _ => (time_word_bound F (t i) hF).1.smul (a i))
  refine ⟨hf,hb.trans ?_⟩
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [test_smul (time_word_bound F (t i) hF).1]
  exact mul_le_mul_of_nonneg_left (time_word_bound F (t i) hF).2 (norm_nonneg _)

theorem smear_bound (hF : ∀ j, finiteTest r μ (F j)) (hh : Summable (fun j => ‖h j‖)) :
    finiteTest r μ (smearTime r F h) ∧
      testNorm r μ (smearTime r F h) ≤ (∑' j, ‖h j‖) * ∏ j, testNorm r μ (F j) := by
  obtain ⟨hf,hb⟩ := finite_smear (windWeight (windClass r.geometry.n) h)
    (fun i j => (i j).val) hF
  exact ⟨hf,hb.trans (mul_le_mul_of_nonneg_right (wind_bound _ hh)
    (Finset.prod_nonneg (fun _ _ => test_nonneg _ _ _)))⟩

theorem smear_difference (hF : ∀ j, finiteTest r μ (F j))
    (hh : Summable (fun j => ‖h j‖)) (hg : Summable (fun j => ‖g j‖)) :
    testNorm r μ (smearTime r F h - smearTime r F g) ≤
      (∑' j, ‖h j - g j‖) * ∏ j, testNorm r μ (F j) := by
  have he : smearTime r F h - smearTime r F g = smearTime r F (h - g) := by
    simp only [smearTime,wind_sub _ hh hg,sub_smul,Finset.sum_sub_distrib]
  rw [he]
  exact (smear_bound (h := h - g) hF (hh.of_norm.sub hg.of_norm).norm).2

theorem smear_limit (hF : ∀ j, finiteTest r μ (F j)) (hh : Summable (fun j => ‖h j‖)) :
    Tendsto (fun S : Finset (Fin k → ℤ) =>
      testNorm r μ ((∑ t ∈ S, h t • timeWord r F t) - smearTime r F h)) atTop (𝓝 0) := by
  let f := windClass (k:=k) r.geometry.n
  let a := fun i S => (∑ t ∈ S, if f t = i then h t else 0) - windWeight f h i
  have ha (i) : Tendsto (fun S => ‖a i S‖) atTop (𝓝 0) := by
    have hs : Tendsto (fun S => ∑ t ∈ S, if f t = i then h t else 0)
        atTop (𝓝 (windWeight f h i)) := (wind_summable f hh i).hasSum
    simpa only [sub_self,norm_zero,a] using (hs.sub_const (windWeight f h i)).norm
  have hb := (tendsto_finset_sum Finset.univ (fun i _ => ha i)).mul_const
    (∏ j, testNorm r μ (F j))
  simp only [Finset.sum_const_zero,zero_mul] at hb
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb
    (fun _ => test_nonneg _ _ _) (fun S => ?_)
  have he : (∑ t ∈ S, h t • timeWord r F t) - smearTime r F h =
      ∑ i, a i S • timeWord r F (fun j => (i j).val) := by
    simp only [a,sub_smul,Finset.sum_sub_distrib,Finset.sum_smul]
    congr 1
    rw [Finset.sum_comm]
    simp only [ite_smul,zero_smul,Finset.sum_ite_eq,Finset.mem_univ,ite_true,f,word_residue]
  dsimp only
  rw [he]
  exact (finite_smear (fun i => a i S) (fun i j => (i j).val) hF).2

end XuGap.Su2Construction
end
