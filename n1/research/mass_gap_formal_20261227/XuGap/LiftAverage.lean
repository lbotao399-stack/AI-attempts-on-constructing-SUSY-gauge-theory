import XuGap.LiftSeries

/-!
# Exchange of the short time average with an arbitrary Schwartz multiplier
-/
noncomputable section
open MeasureTheory Real Filter Topology
open scoped ComplexConjugate SchwartzMap FourierTransform ContDiff ENat InnerProductSpace
namespace XuGap

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
variable {m : ℕ} {C : ℝ} (T : LowerTransfer X m C)

theorem LowerTransfer.part_cont (f : TimeTest) (j : ℕ) :
    Continuous (T.part f j) := by
  have h : Continuous (T.orbit f j) :=
    continuous_iff_continuousAt.mpr fun z => (T.orbit_deriv f j z).continuousAt
  simpa only [Function.comp_def,T.real] using h.comp Complex.continuous_ofReal

theorem LowerTransfer.continuous (f : TimeTest) :
    Continuous (T.translate f) :=
  continuous_tsum (T.part_cont f) (lift_summable (liftCost_nonneg T.nonneg m f)) (T.bound f)

omit [CompleteSpace X] in
theorem LowerTransfer.exchange (f g : TimeTest) (j : ℕ) :
    (∫ t, g t • T.part f j t) = ∫ s, f s • T.part g j s := by
  let F (t s : ℝ) := g t • f s • T.block j (s+t)
  have hb : Continuous (T.block j) :=
    continuous_iff_continuousAt.mpr fun t => (T.derivative j t).continuousAt
  have hc : Continuous (Function.uncurry F) :=
    (g.continuous.comp continuous_fst).smul ((f.continuous.comp continuous_snd).smul
      (hb.comp (continuous_snd.add continuous_fst)))
  have hi : Integrable (Function.uncurry F) (volume.prod volume) := by
    refine ((g.integrable.norm.mul_prod f.integrable.norm).mul_const
      (C * (1+(j:ℝ))^m)).mono' hc.aestronglyMeasurable ?_
    filter_upwards with p
    simp only [Function.uncurry,F,norm_smul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (T.point j (p.2+p.1)) (norm_nonneg _)) (norm_nonneg _)
  have h := integral_integral_swap hi
  unfold F at h
  unfold part
  simp_rw [← integral_smul]
  refine h.trans ?_
  exact integral_congr_ae (Eventually.of_forall fun s =>
    integral_congr_ae (Eventually.of_forall fun t => by dsimp only; rw [smul_comm,add_comm]))

theorem LowerTransfer.series_average (f g : TimeTest) :
    (∫ t, g t • T.translate f t) = ∑' j, ∫ t, g t • T.part f j t := by
  let F (j : ℕ) (t : ℝ) := g t • T.part f j t
  have hi (j : ℕ) : Integrable (F j) :=
    smear_integrable volume g (T.part_cont f j) (T.bound f j)
  have hs : Summable (fun j => ∫ t, ‖F j t‖) := by
    refine ((lift_summable (liftCost_nonneg T.nonneg m f)).mul_left
      (∫ t, ‖g t‖)).of_nonneg_of_le (fun j => integral_nonneg fun _ => norm_nonneg _) ?_
    intro j
    rw [← integral_mul_const]
    apply integral_mono (hi j).norm (g.integrable.norm.mul_const _)
    intro t
    simp only [F,norm_smul]
    exact mul_le_mul_of_nonneg_left (T.bound f j t) (norm_nonneg _)
  refine Eq.trans ?_ (integral_tsum_of_summable_integral_norm hi hs).symm
  exact integral_congr_ae (Eventually.of_forall fun t => ((T.summable f t).tsum_const_smul _).symm)

theorem LowerTransfer.swap (f g : TimeTest) :
    (∫ t, g t • T.translate f t) = ∫ s, f s • T.translate g s := by
  rw [T.series_average,T.series_average]
  exact tsum_congr (T.exchange f g)

theorem LowerTransfer.average_mem (S : Submodule ℂ X) (hc : IsClosed (S : Set X))
    (f g : TimeTest) (h : ∀ t, T.translate f t ∈ S) :
    (∫ t, f t • T.translate g t) ∈ S := by
  haveI : IsClosed (S : Set X) := hc
  let Q : X →L[ℂ] X ⧸ S := S.mkQ.mkContinuous 1 (fun x => by
    rw [one_mul]; exact Submodule.Quotient.norm_mk_le S x)
  have he (t) : Q (T.translate f t) = 0 := (Submodule.Quotient.mk_eq_zero S).mpr (h t)
  rw [← T.swap]
  apply (Submodule.Quotient.mk_eq_zero S).mp
  change Q _ = 0
  rw [← Q.integral_comp_comm (smear_integrable volume g (T.continuous f) (T.norm f))]
  simp_rw [map_smul,he,smul_zero]
  simp

#print axioms XuGap.LowerTransfer.part_cont
#print axioms XuGap.LowerTransfer.continuous
#print axioms XuGap.LowerTransfer.exchange
#print axioms XuGap.LowerTransfer.series_average
#print axioms XuGap.LowerTransfer.swap
#print axioms XuGap.LowerTransfer.average_mem

end XuGap
