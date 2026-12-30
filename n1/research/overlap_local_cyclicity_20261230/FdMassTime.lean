import FdMassNorm
import FdTraceBound
import FdSharpDecay

/-!
# Continuity and integrable time decay of the spatial grid mass
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap ENNReal
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorValue InsertionEstimate WordEstimate
namespace FieldReconstruction
variable {T : Theory}

open GoT.Point

theorem translated_mass (j : ℕ) (f : Test) :
    Continuous (fun x => gridMass j (planeRestrict (tr x f))) := by
  obtain ⟨C,P,c,b⟩ := restrict_bound j
  refine continuous_iff_continuousAt.mpr fun x => ?_
  obtain ⟨D,_,h⟩ := sn_cont P (tr x f)
  rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
  have t : Tendsto (fun y => C * (D * ‖y-x‖)) (𝓝 x) (𝓝 0) := by
    have q : Continuous (fun y => C * (D * ‖y-x‖)) := by fun_prop
    simpa using q.tendsto x
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ t
  filter_upwards [Metric.closedBall_mem_nhds x one_pos] with y hy
  have u : ‖y-x‖ ≤ 1 := by simpa [dist_eq_norm] using hy
  refine ((spatialSeminorm j).norm_sub_map_le_sub (planeRestrict (tr y f))
    (planeRestrict (tr x f))).trans ?_
  rw [← map_sub]
  refine (b _).2.2.trans (mul_le_mul_of_nonneg_left ?_ c)
  simpa only [tr_tr,sub_add_cancel] using h (y-x) u

theorem grid_weight (j : ℕ) (a t : ℝ) (m : ℕ) (f : Test) :
    gridMass j (spatialSlice t ((factorTime a ^ m) f)) =
      ‖1+a*t‖^m * gridMass j (spatialSlice t f) := by
  have u : spatialSlice t ((factorTime a ^ m) f) =
      (((1+a*t : ℝ) : ℂ)^m) • spatialSlice t f := by
    ext x
    rw [slice_apply,SchwartzMap.smul_apply,slice_apply,time_weight,PiLp.add_apply,
      embed_zero,zero_add,clock_component,smul_eq_mul]
  rw [u]
  change spatialSeminorm j (_ • _) = _
  rw [map_smul_eq_mul,norm_pow,Complex.norm_real]
  rfl

theorem grid_decay (j : ℕ) :
    ∃ (C : ℝ) (S : Finset (ℕ × ℕ)), 0 ≤ C ∧ ∀ (f : Test) (t : ℝ),
      gridMass j (spatialSlice t f) ≤ decayTime t * C * sn S f := by
  obtain ⟨C,S,h,b⟩ := restrict_bound j
  obtain ⟨D,M,P,d,g⟩ := translate_cost S
  obtain ⟨R,Q,p,k⟩ := weight_bound P (M+2)
  refine ⟨C * D * R,Q,by positivity,fun f t => ?_⟩
  obtain ⟨a,e,u⟩ := choose_weight P (M+2) f t
  have z : gridMass j (spatialSlice t ((factorTime a ^ (M+2)) f)) ≤
      C * sn S (tr (-clock t) ((factorTime a ^ (M+2)) f)) := (b _).2.2
  rw [grid_weight,e,Real.norm_of_nonneg (by positivity)] at z
  have l := g ((factorTime a ^ (M+2)) f) (-clock t)
  rw [norm_neg,clock_norm] at l
  have i := l.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (u.trans (k f)) d) (by positivity))
  apply le_of_mul_le_mul_left _ (show 0 < (1 + ‖t‖) ^ (M+2) by positivity)
  refine z.trans ((mul_le_mul_of_nonneg_left i h).trans_eq ?_)
  rw [← decay_cancel t M]
  ring

#print axioms FieldReconstruction.translated_mass
#print axioms FieldReconstruction.grid_weight
#print axioms FieldReconstruction.grid_decay
end FieldReconstruction
