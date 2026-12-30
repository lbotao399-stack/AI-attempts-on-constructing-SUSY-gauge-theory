import Recon.Compose.Central

/-!
# The node `MeanErgodic`

The vectors whose means tend to zero are a closed subspace, since the means are contractions. It contains `U(a) u - u`: the box and the box moved by
`a / R` differ by a set of small volume. So its orthogonal complement lies in `Fix U`, and it contains the complement of `Fix U`.
-/

noncomputable section

open scoped InnerProductSpace Topology symmDiff
open MeasureTheory Filter GoT

namespace Recon
namespace Mean

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (U : PoincareRep H)

/-- The mean over the box `r • farBox`. -/
def mean (r : ℝ) (v : H) : H := ∫ y in farBox, U.trans (r • y) v

theorem mean_add (r : ℝ) (v w : H) : mean U r (v + w) = mean U r v + mean U r w := by
  simp only [mean, map_add]
  exact integral_add (Cen.box_int U r v) (Cen.box_int U r w)

omit [CompleteSpace H] in
theorem mean_smul (r : ℝ) (c : ℂ) (v : H) : mean U r (c • v) = c • mean U r v := by
  simp only [mean, map_smul]
  exact integral_smul c _

/-- The volume of the box. -/
def vol : ℝ := (volume farBox).toReal

omit [CompleteSpace H] in
theorem mean_le (r : ℝ) (v : H) : ‖mean U r v‖ ≤ ‖v‖ * vol :=
  norm_setIntegral_le_of_norm_le_const Cen.box_finite fun _ _ => (LinearIsometryEquiv.norm_map _ _).le

/-- The box moved by `b`. -/
def moved (b : E4) : Set E4 := (fun y => y - b) ⁻¹' farBox

theorem moved_meas (b : E4) : MeasurableSet (moved b) := Cen.box_meas.preimage (by fun_prop)

theorem moved_finite (b : E4) : volume (moved b) < ⊤ := by
  rw [moved, (measurePreserving_sub_right volume b).measure_preimage Cen.box_meas.nullMeasurableSet]
  exact Cen.box_finite

theorem moved_small : Tendsto (fun b : E4 => (volume (moved b ∆ farBox)).toReal) (𝓝 0) (𝓝 0) := by
  let f : C(E4, C(E4, E4)) := ContinuousMap.curry ⟨fun p : E4 × E4 => p.2 - p.1, by fun_prop⟩
  have h := tendsto_measure_symmDiff_preimage_nhds_zero (μ := volume) (ν := volume) (f := f) (g := f 0) (s := farBox)
    (f.continuous.tendsto 0) (Eventually.of_forall fun b => measurePreserving_sub_right volume b) (measurePreserving_sub_right volume 0)
    Cen.box_meas.nullMeasurableSet Cen.box_finite.ne
  have e : (f 0) ⁻¹' farBox = farBox := by ext y; simp [f]
  rw [e] at h
  exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h

/-- The mean of `U(a) u - u` is small. -/
theorem mean_diff {r : ℝ} (hr : r ≠ 0) (a : E4) (u : H) :
    ‖mean U r (U.trans a u - u)‖ ≤ 2 * ‖u‖ * (volume (moved (r⁻¹ • a) ∆ farBox)).toReal := by
  set b := r⁻¹ • a
  let g : E4 → H := fun y => U.trans (r • y) u
  have cg : Continuous g := (U.trans_continuous u).comp (continuous_const_smul r)
  have ng (y) : ‖g y‖ ≤ ‖u‖ := (LinearIsometryEquiv.norm_map _ _).le
  have ig {S : Set E4} (hS : volume S < ⊤) : IntegrableOn g S :=
    Measure.integrableOn_of_bounded hS.ne cg.aestronglyMeasurable (M := ‖u‖) (Eventually.of_forall ng)
  have e1 : mean U r (U.trans a u) = ∫ y in moved b, g y := by
    have := (measurePreserving_add_right volume b).setIntegral_preimage_emb (measurableEmbedding_addRight b) g (moved b)
    rw [← this]
    have s : (fun y => y + b) ⁻¹' moved b = farBox := by ext y; simp [moved]
    rw [s, mean]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    change U.trans (r • y) (U.trans a u) = U.trans (r • (y + b)) u
    rw [← U.trans_add, smul_add, smul_inv_smul₀ hr]
  have e2 : mean U r (U.trans a u - u) = (∫ y in moved b \ farBox, g y) - ∫ y in farBox \ moved b, g y := by
    have : mean U r (U.trans a u - u) = mean U r (U.trans a u) - mean U r u := by
      rw [sub_eq_add_neg, mean_add, ← neg_one_smul ℂ u, mean_smul, neg_one_smul, sub_eq_add_neg]
    rw [this, e1, ← integral_inter_add_diff Cen.box_meas (ig (moved_finite b)), show mean U r u = ∫ y in farBox, g y from rfl,
      ← integral_inter_add_diff (s := farBox) (moved_meas b) (ig Cen.box_finite), Set.inter_comm farBox]
    abel
  have fin : volume (moved b ∆ farBox) < ⊤ :=
    (measure_mono (Set.symmDiff_subset_union)).trans_lt (measure_union_lt_top (moved_finite b) Cen.box_finite)
  have part {S : Set E4} (hS : S ⊆ moved b ∆ farBox) : ‖∫ y in S, g y‖ ≤ ‖u‖ * (volume (moved b ∆ farBox)).toReal := by
    refine (norm_setIntegral_le_of_norm_le_const ((measure_mono hS).trans_lt fin) fun y _ => ng y).trans ?_
    exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono fin.ne (measure_mono hS)) (norm_nonneg _)
  rw [e2]
  refine (norm_sub_le _ _).trans ?_
  have p1 := part (S := moved b \ farBox) fun y hy => Or.inl hy
  have p2 := part (S := farBox \ moved b) fun y hy => Or.inr hy
  linarith

/-- The vectors whose means tend to zero. -/
def null (s : ℝ) : Submodule ℂ H where
  carrier := {v | Tendsto (fun R : ℝ => mean U (s * R) v) atTop (𝓝 0)}
  zero_mem' := by
    have : ∀ r, mean U r (0 : H) = 0 := fun r => by simp [mean]
    simp only [Set.mem_setOf_eq, this]; exact tendsto_const_nhds
  add_mem' := fun {v w} hv hw => by
    simp only [Set.mem_setOf_eq, mean_add]
    simpa using Tendsto.add hv hw
  smul_mem' := fun c v hv => by
    simp only [Set.mem_setOf_eq, mean_smul]
    simpa using Tendsto.const_smul hv c

theorem null_closed (s : ℝ) : IsClosed (null U s : Set H) := by
  refine isClosed_of_closure_subset fun v hv => ?_
  change Tendsto _ _ _
  refine Metric.tendsto_nhds.mpr fun ε e0 => ?_
  have k0 : 0 ≤ vol := ENNReal.toReal_nonneg
  obtain ⟨w, hw, d⟩ := Metric.mem_closure_iff.mp hv (ε / 2 / (vol + 1)) (by positivity)
  filter_upwards [Metric.tendsto_nhds.mp (show Tendsto _ _ _ from hw) (ε / 2) (by positivity)] with R hR
  rw [dist_zero_right] at hR ⊢
  have e : mean U (s * R) v = mean U (s * R) (v - w) + mean U (s * R) w := by rw [← mean_add, sub_add_cancel]
  have b := mean_le U (s * R) (v - w)
  rw [dist_eq_norm, lt_div_iff₀ (by positivity)] at d
  rw [e]
  have := norm_add_le (mean U (s * R) (v - w)) (mean U (s * R) w)
  nlinarith [norm_nonneg (v - w)]

theorem diff_mem {s : ℝ} (hs : s ≠ 0) (a : E4) (u : H) : U.trans a u - u ∈ null U s := by
  change Tendsto _ _ _
  have l : Tendsto (fun R : ℝ => (s * R)⁻¹ • a) atTop (𝓝 0) := by
    have : Tendsto (fun R : ℝ => (s⁻¹ * R⁻¹) • a) atTop (𝓝 ((s⁻¹ * 0) • a)) := (tendsto_inv_atTop_zero.const_mul _).smul_const a
    simpa [mul_comm] using this
  have := (moved_small.comp l).const_mul (2 * ‖u‖)
  rw [mul_zero] at this
  refine squeeze_zero_norm' ?_ this
  filter_upwards [eventually_gt_atTop 0] with R hR
  exact mean_diff U (mul_ne_zero hs hR.ne') a u

theorem null_perp {s : ℝ} (hs : s ≠ 0) : (null U s)ᗮ ≤ Fix U := by
  intro w hw x
  have h (u : H) : ⟪u, U.trans x w - w⟫_ℂ = 0 := by
    have := (Submodule.mem_orthogonal _ _).mp hw _ (diff_mem U hs (-x) u)
    rw [inner_sub_left, Smear.trans_neg_inner, neg_neg] at this
    rw [inner_sub_right, this]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (h _))

theorem perp_le {s : ℝ} (hs : s ≠ 0) : (Fix U)ᗮ ≤ null U s := by
  have h := Submodule.orthogonal_le (null_perp U hs)
  rwa [Submodule.orthogonal_orthogonal_eq_closure, (null_closed U s).submodule_topologicalClosure_eq] at h

theorem box_volume : volume farBox = 1 := by
  have m := EuclideanSpace.volume_preserving_measurableEquiv (Fin 4)
  let lo : Fin 4 → ℝ := ![0, 3, 0, 0]
  let hi : Fin 4 → ℝ := ![1, 4, 1, 1]
  have e : farBox = (EuclideanSpace.measurableEquiv (Fin 4)) ⁻¹' Set.Icc lo hi := by
    ext y
    simp only [farBox, Set.mem_setOf_eq, Set.mem_preimage, Set.mem_Icc, Pi.le_def, Fin.forall_fin_succ, lo, hi]
    simp [EuclideanSpace.measurableEquiv]
    tauto
  rw [e, m.measure_preimage measurableSet_Icc.nullMeasurableSet, Real.volume_Icc_pi, Fin.prod_univ_four]
  simp [lo, hi]
  norm_num

end Mean

namespace Cen

theorem meanErgodic : MeanErgodic := by
  intro H _ _ _ U
  haveI : CompleteSpace (Fix U) := (fix_closed U).completeSpace_coe
  let P : H →L[ℂ] H := (Fix U).subtypeL.comp (Fix U).orthogonalProjection
  have P1 (v) (hv : v ∈ Fix U) : P v = v := congrArg Subtype.val ((Fix U).orthogonalProjection_mem_subspace_eq_self ⟨v, hv⟩)
  have Pm (v) : P v ∈ Fix U := ((Fix U).orthogonalProjection v).2
  refine ⟨P, Pm, P1, fun v w => ((Fix U).inner_orthogonalProjection_left_eq_right w v).symm, fun s hs v => ?_⟩
  have s0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  have z : Tendsto (fun R : ℝ => Mean.mean U (s * R) (v - P v)) atTop (𝓝 0) :=
    Mean.perp_le U s0 ((Fix U).sub_orthogonalProjection_mem_orthogonal v)
  have f (r : ℝ) : Mean.mean U r (P v) = P v := by
    have : ∀ y : E4, U.trans (r • y) (P v) = P v := fun y => Pm v _
    simp only [Mean.mean, this]
    simp [Mean.box_volume, Measure.real]
  have := z.add_const (P v)
  rw [zero_add] at this
  refine this.congr fun R => ?_
  have e := Mean.mean_add U (s * R) (v - P v) (P v)
  rw [sub_add_cancel, f] at e
  exact e.symm

example : MeanErgodic := meanErgodic

end Cen
end Recon
