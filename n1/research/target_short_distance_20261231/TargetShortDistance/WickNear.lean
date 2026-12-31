import TargetShortDistance.WickPoint
import TargetShortDistance.Sampling

/-! The propagated two- and four-point integrals converge as the windows narrow. -/

namespace TargetReconstruction.ShortTest
open Complex MeasureTheory Filter Paper
open scoped Topology SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}
  {j : (Field → ℂ) →ₗ[ℂ] V}

variable {B F K : Two} {b f c : ℂ} {d m : ℕ}

theorem placed {x z : Fin m → Space} (hx : x ∈ Metric.closedBall z (1/4)) (i : Fin m) :
    |x i 3 - z i 3| ≤ 1/4 := by
  rw [Metric.mem_closedBall,dist_pi_le_iff (by norm_num : (0:ℝ) ≤ 1/4)] at hx
  have e := PiLp.norm_apply_le (x i - z i) 3
  rw [PiLp.sub_apply,Real.norm_eq_abs] at e
  exact e.trans (by simpa only [dist_eq_norm] using hx i)

theorem axis_gap {i k : Fin 4} (h : i < k) : centre k 3 + 1 ≤ centre i 3 := by
  rw [centre_time,centre_time]
  have e : (i.val:ℝ) + 1 ≤ k.val := by exact_mod_cast Nat.succ_le_of_lt h
  linarith

theorem Axis.edge (h : Axis K c d) {z : Fin m → Space} {i k : Fin m}
    (e : z k 3 + 1 ≤ z i 3) {x : Fin m → Space} (hx : x ∈ Metric.closedBall z (1/4)) :
    ContinuousAt (fun y => K (y i) (y k)) x := by
  have q : x k 3 < x i 3 := by
    linarith [(abs_le.mp (placed hx i)).1,(abs_le.mp (placed hx k)).2]
  exact (h.smooth _ _ q).comp (f := fun y : Fin m → Space => (y i,y k)) ((continuous_apply i).continuousAt.prodMk
    (continuous_apply k).continuousAt)

theorem Axis.edges (h : Axis K c d) {x : Fin 4 → Space}
    (hx : x ∈ Metric.closedBall centre (1/4)) (p : Fin 3) :
    ContinuousAt (fun y => paired K y p) x := by
  have e (i k : Fin 4) (q : i < k) := h.edge (axis_gap q) hx
  by_cases z : p = 0
  · simp only [paired,if_pos z]
    exact (e 0 1 (by decide)).mul (e 2 3 (by decide))
  by_cases u : p = 1
  · simp only [paired,if_neg z,if_pos u]
    exact (e 0 2 (by decide)).mul (e 1 3 (by decide))
  simp only [paired,if_neg z,if_neg u]
  exact (e 0 3 (by decide)).mul (e 1 2 (by decide))

theorem near4 (hb : Axis B b 4) (hf : Axis F f 3) : Near centre (free4 B F) := by
  intro x hx
  apply ContinuousAt.continuousWithinAt
  unfold free4
  simp_rw [freeCompositeFour_expand]
  unfold ContinuousAt
  apply tendsto_finsetSum
  intro p _
  apply tendsto_finsetSum
  intro q _
  exact continuousAt_const.mul (((hb.edges hx p).mul continuousAt_const).mul (hf.edges hx q))

theorem near2 (hb : Axis B b 4) (hf : Axis F f 3) {i k : Fin 4} (hik : i < k) :
    Near (slice i k) (free2 B F) := by
  intro x hx
  have e : slice i k 1 3 + 1 ≤ slice i k 0 3 := axis_gap hik
  exact ((continuousAt_const.mul (hb.edge e hx)).mul (hf.edge e hx)).continuousWithinAt

def four (B F : Two) (p : ℕ) := sample p centre (free4 B F)
def two (B F : Two) (p : ℕ) (i k : Fin 4) := sample p (slice i k) (free2 B F)

theorem profile_defect (hb : Axis B b 4) (hf : Axis F f 3) (sb : b ≠ 0) (sf : f ≠ 0) :
    ∀ᶠ p in atTop, four B F p ≠ prediction (two B F p) := by
  have t (i k : Fin 4) (e : i < k) :
      Tendsto (fun p => two B F p i k) atTop (𝓝 (free2 B F (slice i k))) :=
    (near2 hb hf e).limit
  have u : Tendsto (fun p => prediction (two B F p)) atTop
      (𝓝 (prediction (fun i k => free2 B F (slice i k)))) :=
    (((t 0 1 (by decide)).mul (t 2 3 (by decide))).sub
      ((t 0 2 (by decide)).mul (t 1 3 (by decide)))).add
        ((t 0 3 (by decide)).mul (t 1 2 (by decide)))
  exact ((near4 hb hf).limit.sub u).eventually_ne (sub_ne_zero.mpr
    (point_defect hb hf sb sf)) |>.mono fun _ h => sub_ne_zero.mp h

end
end TargetReconstruction.ShortTest
