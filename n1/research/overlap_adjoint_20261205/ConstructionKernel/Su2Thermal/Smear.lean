import Su2Thermal.Invariant

open Thermal
namespace Thermal.Su2Construction
export XuGap.Su2Construction (windClass)
end Thermal.Su2Construction
set_option maxHeartbeats 1400000
set_option maxRecDepth 4400

/-! Rectangular adaptation of n1/research/overlap_adjoint_20261205/ConstructionKernel/Su2Construction/SmearData.lean at c57c87469. -/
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

def timeWord (r : FixedRegulator) (P : Fin k → SourcePolynomial r) (t : Fin k → ℤ) :
    SourcePolynomial r := (List.ofFn (fun j => timeShift r (t j) (P j))).prod

def smearTime (r : FixedRegulator) (P : Fin k → SourcePolynomial r) (h : (Fin k → ℤ) → ℂ) :
    SourcePolynomial r :=
  ∑ i : Fin k → Fin (2*r.geometry.n.time), windWeight (windClass r.geometry.n.time) h i •
    timeWord r P (fun j => (i j).val)

end Thermal.Su2Construction
end
end

/-! Rectangular adaptation of n1/research/overlap_adjoint_20261205/ConstructionKernel/Su2Construction/TimeWord.lean at c57c87469. -/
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

theorem time_twice (r : FixedRegulator) (P : SourcePolynomial r) :
    timeShift r ((2*r.geometry.n.time:ℕ):ℤ) P = P := by
  rw [two_mul,Nat.cast_add,← time_add]
  funext U
  simp only [timeShift,moveSource,time_cfg_period]
  let R := (timeMove (n:=r.geometry.n) (r.geometry.n.time:ℤ)).row
  have h : ∀ v, R v = -v := time_row_period
  suffices he : ∀ p, ExteriorAlgebra.map R (ExteriorAlgebra.map R p) = p from he _
  intro p
  induction p using ExteriorAlgebra.induction with
  | algebraMap => simp
  | ι v => simp only [ExteriorAlgebra.map_apply_ι,h,neg_neg]
  | mul _ _ ha hb => rw [map_mul,map_mul,ha,hb]
  | add _ _ ha hb => rw [map_add,map_add,ha,hb]

theorem time_many (r : FixedRegulator) (P : SourcePolynomial r) (s : ℤ) :
    timeShift r (((2*r.geometry.n.time:ℕ):ℤ) * s) P = P := by
  let a : ℤ := ((2*r.geometry.n.time:ℕ):ℤ)
  have h : timeShift r a P = P := time_twice r P
  have hn : timeShift r (-a) P = P := by
    have hh := congrArg (timeShift r (-a)) h
    rw [time_add,neg_add_cancel,time_zero] at hh
    exact hh.symm
  change timeShift r (a*s) P = P
  induction s using Int.induction_on with
  | hz => rw [mul_zero,time_zero]
  | hp i ih => rw [mul_add,mul_one,← time_add,h,ih]
  | hn i ih => rw [mul_sub,mul_one,sub_eq_add_neg,← time_add,hn,ih]

theorem time_residue (r : FixedRegulator) (P : SourcePolynomial r) (s : ℤ) :
    timeShift r (cls (2*r.geometry.n.time) s).val P = timeShift r s P := by
  rw [cls_value,Int.emod_def,sub_eq_add_neg,← mul_neg,← time_add,time_many]

theorem word_residue (r : FixedRegulator) (F : Fin k → SourcePolynomial r) (t : Fin k → ℤ) :
    timeWord r F (fun j => (windClass r.geometry.n.time t j).val) = timeWord r F t := by
  simp only [timeWord,windClass,time_residue]

theorem time_word_bound (F : Fin k → SourcePolynomial r) (t : Fin k → ℤ)
    (h : ∀ j, finiteTest r μ (F j)) :
    finiteTest r μ (timeWord r F t) ∧
      testNorm r μ (timeWord r F t) ≤ ∏ j, testNorm r μ (F j) := by
  induction k with
  | zero =>
    simp only [timeWord,List.ofFn_zero,List.prod_nil,Finset.univ_eq_empty,Finset.prod_empty]
    exact ⟨⟨_,Presentation.unit _ _⟩,presentation_bounds (Presentation.unit _ _)⟩
  | succ k ih =>
    have hf := (time_preserves (t 0) (F 0) μ).mpr (h 0)
    obtain ⟨hg,hb⟩ := ih (fun j => F j.succ) (fun j => t j.succ) (fun j => h j.succ)
    rw [timeWord,List.ofFn_succ,List.prod_cons,Fin.prod_univ_succ]
    refine ⟨hf.mul hg,(test_mul hf hg).trans ?_⟩
    rw [time_isometry]
    exact mul_le_mul_of_nonneg_left hb (test_nonneg _ _ _)

theorem reflected_unit (r : FixedRegulator) : reflected r 1 = 1 := by
  funext U
  simp only [reflected,timeShift,moveSource,mirrorSource,Pi.one_apply,XuGap.Su2Construction.AntiLift.one,map_one]

theorem reflected_word (r : FixedRegulator) (F : Fin k → SourcePolynomial r) (t : Fin k → ℤ) :
    reflected r (timeWord r F t) =
      timeWord r (fun i => reflected r (F i.rev)) (fun i => -t i.rev) := by
  induction k with
  | zero => simp [timeWord,reflected_unit]
  | succ k ih =>
    rw [timeWord,List.ofFn_succ,List.prod_cons,reflected_mul,reflected_time]
    have he := ih (fun j => F j.succ) (fun j => t j.succ)
    unfold timeWord at *
    rw [he,List.ofFn_succ' (n:=k)]
    simp only [List.concat_eq_append,List.prod_append,List.prod_singleton,Fin.rev_castSucc,Fin.rev_last]

theorem time_word_invariant (F : Fin k → SourcePolynomial r) (t : Fin k → ℤ)
    (h : ∀ j, invariantSource r (F j)) : invariantSource r (timeWord r F t) := by
  induction k with
  | zero =>
    intro g U _
    simp [timeWord]
  | succ k ih =>
    rw [timeWord,List.ofFn_succ,List.prod_cons]
    exact ((h 0).move (timeMove _)).mul
      (ih (fun i => F i.succ) (fun i => t i.succ) (fun i => h i.succ))

end Thermal.Su2Construction
end
end

/-! Rectangular adaptation of n1/research/overlap_adjoint_20261205/ConstructionKernel/Su2Construction/TimeSmear.lean at c57c87469. -/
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
  obtain ⟨hf,hb⟩ := finite_smear (windWeight (windClass r.geometry.n.time) h)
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
  let f := windClass (k:=k) r.geometry.n.time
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

end Thermal.Su2Construction
end
end

/-! Rectangular adaptation of n1/research/overlap_adjoint_20261205/ConstructionKernel/Su2Construction/SmearRead.lean at c57c87469. -/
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
variable {F : Fin k → SourcePolynomial r} {h g : (Fin k → ℤ) → ℂ}
variable {I : Type}

theorem test_integral_sum (m : ℝ) (S : Set r.gaugeConfig) (A : Finset I)
    (X : I → SourcePolynomial r) (hX : ∀ i, finiteTest r μ (X i)) :
    testIntegral r m (∑ i ∈ A, X i) S = ∑ i ∈ A, testIntegral r m (X i) S := by
  classical
  induction A using Finset.induction_on with
  | empty => simp [testIntegral,testDensity]
  | @insert i A hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,test_add m S (hX i)
      (test_sum A X (fun j _ => hX j)).1,ih]

theorem smear_read (m : ℝ) (S : Set r.gaugeConfig) (hF : ∀ j, finiteTest r μ (F j))
    (hh : Summable (fun j => ‖h j‖)) :
    HasSum (fun t => h t * testIntegral r m (timeWord r F t) S)
      (testIntegral r m (smearTime r F h) S) := by
  rw [smearTime,test_integral_sum (μ:=μ) m S _ _ (fun i =>
    (time_word_bound F _ hF).1.smul _)]
  simp only [test_linear]
  simpa only [word_residue] using wind_sum (windClass r.geometry.n.time) hh
    (fun i => testIntegral r m (timeWord r F (fun j => (i j).val)) S)

theorem invariantSource.sum (A : Finset I) (X : I → SourcePolynomial r)
    (hX : ∀ i, invariantSource r (X i)) : invariantSource r (∑ i ∈ A, X i) := by
  classical
  induction A using Finset.induction_on with
  | empty => intro g U _; simp
  | @insert i A hi ih =>
    rw [Finset.sum_insert hi]
    exact (hX i).add ih

theorem smear_invariant (hF : ∀ j, invariantSource r (F j)) (h : (Fin k → ℤ) → ℂ) :
    invariantSource r (smearTime r F h) :=
  invariantSource.sum _ _ (fun _ => (time_word_invariant F _ hF).smul _)

theorem reflect_sum (A : Finset I) (X : I → SourcePolynomial r) :
    reflected r (∑ i ∈ A, X i) = ∑ i ∈ A, reflected r (X i) := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    simpa using reflected_smul r 0 (1 : SourcePolynomial r)
  | @insert i A hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,reflected_add,ih]

theorem smear_reflected (r : FixedRegulator) (F : Fin k → SourcePolynomial r)
    (h : (Fin k → ℤ) → ℂ) :
    reflected r (smearTime r F h) =
      ∑ i : Fin k → Fin (2*r.geometry.n.time), star (windWeight (windClass r.geometry.n.time) h i) •
        timeWord r (fun j => reflected r (F j.rev)) (fun j => -((i j.rev).val : ℤ)) := by
  simp only [smearTime,reflect_sum,reflected_smul,reflected_word]

theorem shift_word (r : FixedRegulator) (s : ℤ) (F : Fin k → SourcePolynomial r)
    (t : Fin k → ℤ) :
    timeShift r s (timeWord r F t) = timeWord r F (fun i => s + t i) := by
  induction k with
  | zero =>
    funext U
    simp [timeWord,timeShift,moveSource]
  | succ k ih =>
    have he (A B : SourcePolynomial r) :
        timeShift r s (A * B) = timeShift r s A * timeShift r s B := by
      funext U
      simp [timeShift,moveSource]
    rw [timeWord,List.ofFn_succ,List.prod_cons,he,time_add,timeWord,List.ofFn_succ,List.prod_cons]
    exact congrArg (_ * ·) (ih (fun i => F i.succ) (fun i => t i.succ))

theorem shift_smear (r : FixedRegulator) (s : ℤ) (F : Fin k → SourcePolynomial r)
    (h : (Fin k → ℤ) → ℂ) :
    timeShift r s (smearTime r F h) =
      ∑ i : Fin k → Fin (2*r.geometry.n.time), windWeight (windClass r.geometry.n.time) h i •
        timeWord r F (fun j => s + (i j).val) := by
  have he {J : Type} (A : Finset J) (X : J → SourcePolynomial r) (z : J → ℂ) :
      timeShift r s (∑ i ∈ A, z i • X i) = ∑ i ∈ A, z i • timeShift r s (X i) := by
    funext U
    simp [timeShift,moveSource,Finset.sum_apply]
  rw [smearTime,he]
  simp only [shift_word]

end Thermal.Su2Construction
end
end
