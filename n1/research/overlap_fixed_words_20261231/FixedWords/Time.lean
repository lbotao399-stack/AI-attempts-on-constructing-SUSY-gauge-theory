import FixedWords.Reality
import Recon.Proof.TimeKernel

/-! Uniform time kernel obtained from generator Gram positivity, following Recon.Proof.TimeKernel. -/

noncomputable section

open Filter Topology GoT LatticeGap Function MeasureTheory
open LatticeDag LatticeDag.BoundsSplit LatticeDag.Compact

namespace FixedWords

open scoped ContDiff SchwartzMap Topology
open Filter Function Metric GoT LatticeGap LatticeGap.Xi LatticeDag LatticeDag.Xi LatticeDag.Split LatticeDag.BoundsSplit LatticeDag.FieldNodes SchwartzKernel
open Recon.Smooth

variable {tr : Trajectory} {R : Renormalization tr} {z : ℕ → ℕ → Label → Test → ℂ} {D : Notes tr}

theorem time_kernel (hA : Basis R z D) (hT : LatticeTranslation R) (hC : Contraction) (hG : GramG R D) (hF : FarBdd R) (hS : CutSmooth R) : TimeKernel R D := by
  intro l t ht
  obtain ⟨C, h⟩ := hC l t ht
  refine ⟨|C|, abs_nonneg C, fun s a b ha hb la lb => ?_⟩
  let K : PW D → PW D → ℂ := fun a b => val s.S (reflW D.θ 0 a.1 ++ b.1)
  let τ : ℝ → PW D → PW D := fun t w => if h : 0 ≤ t then ⟨mv (t • e0) w.1, mv_positive w.2.1 h, mv_label w.2.2 _⟩ else w
  have τ1 : ∀ {t : ℝ}, 0 ≤ t → ∀ w, (τ t w).1 = mv (t • e0) w.1 := fun {t} h w => by simp only [τ, dif_pos h]
  have key := h (PW D) K τ (fun n c F => hG s n c (fun i => (F i).1) fun i => (F i).2)
    (fun a => Subtype.ext (by rw [τ1 le_rfl, zero_smul, mv_zero]))
    (fun u v hu hv a => Subtype.ext (by rw [τ1 hu, τ1 hv, τ1 (add_nonneg hu hv), mv_mv, ← add_smul, add_comm]))
    (fun u hu a b => ?_) (fun a b => ?_) (fun a b => ?_) ⟨a, ha, la⟩ ⟨b, hb, lb⟩
  · have e : (fun t => K ⟨a, ha, la⟩ (τ t ⟨b, hb, lb⟩)) =ᶠ[𝓝 t] fun t : ℝ => val s.S (reflW D.θ 0 a ++ mv (t • e0) b) := by
      filter_upwards [lt_mem_nhds ht] with u hu
      change val s.S (_ ++ (τ u _).1) = _
      rw [τ1 hu.le]
    rw [e.iteratedDeriv_eq] at key
    exact key.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
  · change val s.S (reflW D.θ 0 (τ u a).1 ++ b.1) = val s.S (reflW D.θ 0 a.1 ++ (τ u b).1)
    rw [τ1 hu, τ1 hu, reflW_mv]
    have o := far_ordered (refl_ordered D.θ a.2.1 b.2.1) hu
    rw [← val_move hA hT s o (-(u • e0)), mv_app, mv_mv, add_neg_cancel, mv_zero]
  · obtain ⟨C, hC⟩ := hF s _ _ (refl_ordered D.θ a.2.1 b.2.1)
    refine ⟨C, fun u hu => ?_⟩
    change ‖val s.S (_ ++ (τ u b).1)‖ ≤ C
    rw [τ1 hu]; exact hC u hu
  · intro u hu
    refine ContDiffAt.contDiffWithinAt ?_
    have hu' : (0 : ℝ) < u := hu
    have sm := word_smooth hS s (far_ordered (refl_ordered D.θ a.2.1 b.2.1) hu'.le) e0
    have sm' : ContDiffAt ℝ ∞ (fun t : ℝ => val s.S (reflW D.θ 0 a.1 ++ mv ((t - u) • e0) (mv (u • e0) b.1))) u :=
      ContDiffAt.comp u (g := fun t : ℝ => val s.S (reflW D.θ 0 a.1 ++ mv (t • e0) (mv (u • e0) b.1))) (f := fun t => t - u) (by simpa using sm)
        (contDiffAt_id.sub contDiffAt_const)
    refine sm'.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hu'] with v hv
    change val s.S (_ ++ (τ v b).1) = _
    rw [τ1 hv.le, mv_mv, ← add_smul, add_sub_cancel]

end FixedWords

#print axioms FixedWords.time_kernel
