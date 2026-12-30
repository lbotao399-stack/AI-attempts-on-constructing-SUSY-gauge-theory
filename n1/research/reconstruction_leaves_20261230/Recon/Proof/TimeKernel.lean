import Recon.Stmt.TimeCut

/-! # Node `TimeKernel` of `Stmt/TimeCut.lean`: the contraction for reflected words -/

noncomputable section
open scoped ContDiff SchwartzMap Topology
open Filter Function Metric GoT LatticeGap LatticeGap.Xi LatticeDag LatticeDag.Xi LatticeDag.Split LatticeDag.BoundsSplit LatticeDag.FieldNodes SchwartzKernel

namespace Recon.Smooth

variable {tr : Trajectory} {R : Renormalization tr} {z : ℕ → ℕ → Label → Test → ℂ} {D : Notes tr}

theorem mv_zero (l : Wd) : mv (0 : E4) l = l := by
  unfold mv
  refine (List.map_congr_left fun p _ => ?_).trans (List.map_id l)
  rw [shiftT_zero]; rfl

/-- A word with a moved later part, as a family. -/
theorem word_cut (u v : Wd) (j : Fin (u ++ v).length) (hj : j.1 = u.length) (w : E4) :
    u ++ mv w v = List.ofFn fun i => (((u ++ v).get i).1, cut j w (fun i => ((u ++ v).get i).2) i) := by
  refine List.ext_getElem (by simp [mv]) fun i h1 h2 => ?_
  rw [List.getElem_ofFn]
  simp only [cut, List.get_eq_getElem, Fin.le_def, hj]
  by_cases h : i < u.length
  · rw [if_neg (by omega), List.getElem_append_left h, List.getElem_append_left h]
  · rw [if_pos (by omega), List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
    simp [mv]

theorem word_smooth (hS : CutSmooth R) (s : Selection R) {u v : Wd} (h : Ordered (u ++ v)) (n : E4) :
    ContDiffAt ℝ ∞ (fun t : ℝ => val s.S (u ++ mv (t • n) v)) 0 := by
  rcases v with _ | ⟨p, v⟩
  · simpa [mv] using contDiffAt_const
  · have hj : u.length < (u ++ p :: v).length := by simp
    have := hS s _ (fun i => ((u ++ p :: v).get i).1) _ (ordered_tuple h) ⟨u.length, hj⟩ n
    refine this.congr_of_eventuallyEq (.of_forall fun t => ?_)
    dsimp only
    rw [word_cut u (p :: v) ⟨u.length, hj⟩ rfl, val_ofFn]

/-- Words at positive times with generating labels. -/
def PW (D : Notes tr) : Type := {w : Wd // FieldNodes.Positive w ∧ ∀ p ∈ w, p.1 ∈ D.G}

theorem mv_positive {w : Wd} (h : FieldNodes.Positive w) {t : ℝ} (ht : 0 ≤ t) : FieldNodes.Positive (mv (t • e0) w) := by
  refine ⟨mv_ordered h.1 _, fun p hp x hx => ?_⟩
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
  have := h.2 q hq _ (shiftT_supp hx)
  rw [PiLp.sub_apply, e0_zero] at this; linarith

theorem mv_label {w : Wd} (h : ∀ p ∈ w, p.1 ∈ D.G) (v : E4) : ∀ p ∈ mv v w, p.1 ∈ D.G := fun p hp => by
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp; exact h q hq

theorem reflW_mv (θ : Fin 4 → Label → Label) (t : ℝ) (w : Wd) : reflW θ 0 (mv (t • e0) w) = mv (-(t • e0)) (reflW θ 0 w) := by
  unfold reflW mv
  rw [List.map_reverse, List.map_map, List.map_map]
  congr 1
  refine List.map_congr_left fun p _ => ?_
  simp only [comp_apply, reflM, theta_shift]

theorem mv_app (v : E4) (a b : Wd) : mv v (a ++ b) = mv v a ++ mv v b := List.map_append

/-- A reflected word and a word are ordered. -/
theorem refl_ordered {l l' : Wd} (θ : Fin 4 → Label → Label) (h : FieldNodes.Positive l) (h' : FieldNodes.Positive l') : Ordered (reflW θ 0 l ++ l') := by
  have sg : ∀ p ∈ reflW θ 0 l, ∃ q ∈ l, p.2 = theta q.2 := fun p hp => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hp)
    exact ⟨q, hq, reflT_eq _⟩
  refine ⟨fun p hp => ?_, List.pairwise_append.2 ⟨?_, h'.1.2, fun p hp q hq x hx y hy => ?_⟩⟩
  · rcases List.mem_append.1 hp with hp | hp
    · obtain ⟨q, hq, e⟩ := sg p hp
      rw [e]; exact theta_compact (h.1.1 q hq)
    · exact h'.1.1 p hp
  · unfold reflW
    rw [List.pairwise_reverse, List.pairwise_map]
    refine h.1.2.imp fun {p q} hpq x hx y hy => ?_
    simp only [reflM, reflT_eq] at hx hy
    have := hpq _ (theta_supp hy) _ (theta_supp hx)
    rw [flip_zero, flip_zero] at this; linarith
  · obtain ⟨r, hr, e⟩ := sg p hp
    rw [e] at hx
    have h1 := h.2 r hr _ (theta_supp hx)
    have h2 := h'.2 q hq y hy
    rw [flip_zero] at h1; linarith

theorem timeKernel (hA : Leaves R z D) (hT : LatticeTranslation R) (hC : Contraction) (hG : GramG R D) (hF : FarBdd R) (hS : CutSmooth R) : TimeKernel R D := by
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
    rw [← val_mv hA hT s o (-(u • e0)), mv_app, mv_mv, add_neg_cancel, mv_zero]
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

end Recon.Smooth
