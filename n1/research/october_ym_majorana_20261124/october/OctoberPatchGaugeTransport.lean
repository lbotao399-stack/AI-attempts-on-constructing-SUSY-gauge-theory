-- SPDX-License-Identifier: Apache-2.0
import YM.Branch.Predict

/-! Exact October connectors for local lifts with a common central change on each overlap. -/
set_option autoImplicit false
noncomputable section
namespace OctoberRecovery
open YM YM.RG YM.Lattice YM.Wilson

variable {G : Gauge} {c f : Side} (S : StepData c f)

/-- The values of the two patch gauges at their origins are arbitrary. -/
theorem patch_connector (h : S.patch.Branches S.kernel G) (U U' : Config G f)
    (k : Site c → Cover → G.El) (z : Config G c)
    (hu : ∀ x, expandAt (S.ratio.embed x) U' = gauge (k x) (expandAt (S.ratio.embed x) U))
    (hov : ∀ (e : Edge (Site c)) (v : Cover),
      (k e.1 (v + S.patch.L.val • step e.2))⁻¹ * k (e.1 + step e.2) v = z e)
    (hz : ∀ e y, Commute (z e) y) (i : S.SitesChoice) (e : Edge (Site c)) :
    S.connector U' i e = fun v => k e.1 0 * S.connector U i e v *
      (z e * (k (e.1+step e.2) 0)⁻¹) := by
  have hf (x : Site c) (v : S.patch.Points) :
      S.frames U' i x v = k x 0 * S.frames U i x v * (k x v.val)⁻¹ := by
    unfold StepData.frames
    rw [hu, (S.patch.frame_gauged h ..).2]; rfl
  funext v
  unfold StepData.connector
  rw [hf, hf, hu, travel_gauge,
    show List.replicate S.patch.L.val (posDir e.2) = S.repath e.2 from rfl, S.stop_repath]
  simp only [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left]
  rw [← mul_assoc ((k e.1 _)⁻¹), hov, ← mul_assoc (z e), (hz e _).eq, mul_assoc]

theorem patch_density (h : S.patch.Branches S.kernel G) (U U' : Config G f)
    (k : Site c → Cover → G.El) (z : Config G c)
    (hu : ∀ x, expandAt (S.ratio.embed x) U' = gauge (k x) (expandAt (S.ratio.embed x) U))
    (hov : ∀ (e : Edge (Site c)) (v : Cover),
      (k e.1 (v + S.patch.L.val • step e.2))⁻¹ * k (e.1 + step e.2) v = z e)
    (hz : ∀ e y, Commute (z e) y) (β : ℝ) (V : Config G c) :
    S.density β U' (fun e => k e.1 0 * V e * (z e * (k (e.1+step e.2) 0)⁻¹)) =
      S.density β U V := by
  unfold StepData.density
  refine Finset.sum_congr rfl fun i _ => ?_
  have hp (e : Edge (Site c)) := S.patch.bond_gauge (h := h)
    (k e.1 0) (z e * (k (e.1 + step e.2) 0)⁻¹) (S.connector U i.1 e) (i.2 e)
  apply congrArg₂ (· * ·)
  · unfold StepData.likelihood
    apply congr_arg₂
    · exact Finset.prod_congr rfl fun x _ => by rw [hu]; exact (S.patch.frame_gauged h ..).1
    · exact Finset.prod_congr rfl fun e _ => by
        rw [patch_connector S h U U' k z hu hov hz]; exact (hp e).1
  · unfold StepData.noise
    refine Finset.prod_congr rfl fun e _ => ?_
    unfold StepData.prediction
    rw [patch_connector S h U U' k z hu hov hz, (hp e).2]
    have cancel (a x y b : G.El) :
        G.price (a*x*b*(a*y*b)⁻¹) = G.price (x*y⁻¹) := by
      rw [show a*x*b*(a*y*b)⁻¹ = a*(x*y⁻¹)*a⁻¹ by group, G.price_conj]
    simp only [StepData.penaltyWeight, cancel]

private theorem periodic_overlap (t : Site f → G.El) (e : Edge (Site c)) (v : Cover) :
    (t (wrap f (v + S.patch.L.val • step e.2) + S.ratio.embed e.1))⁻¹ *
      t (wrap f v + S.ratio.embed (e.1 + step e.2)) = 1 := by
  rw [map_add, map_nsmul, wrap_step, S.leap]
  rw [show wrap f v + S.patch.L.val • step e.2 + S.ratio.embed e.1 =
      wrap f v + (S.ratio.embed e.1 + S.patch.L.val • step e.2) by abel]
  exact inv_mul_cancel _

/-- The published periodic connector rule is the trivial-overlap specialization. -/
theorem recovered_updateGauged (h : S.patch.Branches S.kernel G) (t : Site f → G.El)
    (U : Config G f) (i : S.SitesChoice) (e : Edge (Site c)) :
    S.connector (gauge t U) i e = fun x => t (S.ratio.embed e.1) * S.connector U i e x *
      (t (S.ratio.embed (e.1+step e.2)))⁻¹ := by
  simpa using patch_connector S h U (gauge t U)
    (fun x v => t (wrap f v + S.ratio.embed x)) (fun _ => 1)
    (fun _ => expandAt_gauge ..) (periodic_overlap S t) (fun _ _ => Commute.one_left _) i e

/-- The published periodic density covariance, recovered with the same patch argument. -/
theorem recovered_covary (h : S.patch.Branches S.kernel G) (t : Site f → G.El)
    (β : ℝ) (U : Config G f) (V : Config G c) :
    S.density β (gauge t U) (gauge (t ∘ S.ratio.embed) V) = S.density β U V := by
  change S.density β (gauge t U) (fun e => t (S.ratio.embed e.1) * V e * (t (S.ratio.embed (e.1 + step e.2)))⁻¹) = _
  simpa using
    patch_density S h U (gauge t U) (fun x v => t (wrap f v + S.ratio.embed x))
      (fun _ => 1) (fun _ => expandAt_gauge ..) (periodic_overlap S t)
      (fun _ _ => Commute.one_left _) β V

#print axioms patch_connector
#print axioms patch_density
#print axioms recovered_updateGauged
#print axioms recovered_covary

end OctoberRecovery
