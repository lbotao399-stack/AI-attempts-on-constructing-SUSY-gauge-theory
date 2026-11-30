-- SPDX-License-Identifier: Apache-2.0
import YM.Branch.Predict

/-! The October kernel with patch gauges that meet across a central winding. -/
set_option autoImplicit false
noncomputable section
namespace OctoberRecovery
open YM YM.RG YM.Lattice YM.Wilson

variable {c f : Side} {G : Gauge} (S : StepData c f)

/-- The patch transformations need only agree on shifted overlaps up to the
central multiplier of the coarse bond. The tags stay fixed in both branches. -/
theorem winding_tags (h : S.patch.Branches S.kernel G) (U U' : Config G f)
    (k : Site c → Cover → G.El) (z : Config G c)
    (hk : ∀ x, k x 0 = 1)
    (hu : ∀ x, expandAt (S.ratio.embed x) U' =
      gauge (k x) (expandAt (S.ratio.embed x) U))
    (hov : ∀ (e : Edge (Site c)) (v : Cover),
      (k e.1 (v + S.patch.L.val • step e.2))⁻¹ * k (e.1 + step e.2) v = z e)
    (hz : ∀ e y, Commute (z e) y)
    (i : S.Choices) : S.likelihood U' i = S.likelihood U i ∧
      S.prediction U' i = fun e => S.prediction U i e * z e := by
  have hf (x : Site c) (v : S.patch.Points) :
      S.frames U' i.1 x v = S.frames U i.1 x v * (k x v.val)⁻¹ := by
    unfold StepData.frames
    rw [hu, (S.patch.frame_gauged h ..).2]
    simp [Patch.changed, show S.patch.center.val = 0 from rfl, hk]
  have hc (e : Edge (Site c)) : S.connector U' i.1 e =
      fun v => S.connector U i.1 e v * z e := by
    funext v
    unfold StepData.connector
    rw [hf, hf, hu, travel_gauge,
      show List.replicate S.patch.L.val (posDir e.2) = S.repath e.2 from rfl, S.stop_repath]
    simp only [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left]
    rw [← mul_assoc ((k e.1 _)⁻¹), hov, (hz e _).eq]
  have hp (e : Edge (Site c)) := S.patch.bond_gauge (h := h) 1 (z e)
    (S.connector U i.1 e) (i.2 e)
  constructor
  · unfold StepData.likelihood
    apply congr_arg₂
    · exact Finset.prod_congr rfl fun x _ => by rw [hu]; exact (S.patch.frame_gauged h ..).1
    · exact Finset.prod_congr rfl fun e _ => by rw [hc]; simpa using (hp e).1
  · funext e
    unfold StepData.prediction
    rw [hc]
    simpa using (hp e).2

theorem winding_density (h : S.patch.Branches S.kernel G) (U U' : Config G f)
    (k : Site c → Cover → G.El) (z : Config G c)
    (hk : ∀ x, k x 0 = 1)
    (hu : ∀ x, expandAt (S.ratio.embed x) U' =
      gauge (k x) (expandAt (S.ratio.embed x) U))
    (hov : ∀ (e : Edge (Site c)) (v : Cover),
      (k e.1 (v + S.patch.L.val • step e.2))⁻¹ * k (e.1 + step e.2) v = z e)
    (hz : ∀ e y, Commute (z e) y) (β : ℝ) (V : Config G c) :
    S.density β U' (fun e => V e * z e) = S.density β U V := by
  unfold StepData.density
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨hm,hp⟩ := winding_tags S h U U' k z hk hu hov hz i
  rw [hm, hp]
  simp [StepData.noise, mul_assoc]

/-- Algebraic crossings of the coordinate seam by a displacement on the cover. -/
def crossings (n : Side) (j : Axis) (x : Site n) (v : Cover) : ℤ :=
  (lift x j + v j) / n.val - lift x j / n.val

private theorem crossings_at (n : Side) (j : Axis) (a v : Cover) :
    crossings n j (wrap n a) v = (a j + v j) / n.val - a j / n.val := by
  have eqv := congr_fun (wrap_lift (wrap n a)) j
  obtain ⟨b,hb⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub ..).mp eqv
  have hh : a j = lift (wrap n a) j + n.val * b := by omega
  have hn : (n.val : ℤ) ≠ 0 := by exact_mod_cast n.property.ne'
  unfold crossings
  conv_rhs => rw [hh]
  rw [show lift (wrap n a) j + n.val * b + v j =
        (lift (wrap n a) j + v j) + n.val * b by ring]
  simp only [Int.add_mul_ediv_left _ _ hn]
  omega

theorem crossings_add (n : Side) (j : Axis) (x : Site n) (v w : Cover) :
    crossings n j x (v+w) = crossings n j x v + crossings n j (wrap n v + x) w := by
  rw [show wrap n v + x = wrap n (lift x + v) by simp [add_comm], crossings_at]
  unfold crossings
  simp only [Pi.add_apply]
  rw [← add_assoc (lift x j) (v j) (w j)]
  omega

theorem crossings_embed (j : Axis) (x : Site c) (v : Cover) :
    crossings f j (S.ratio.embed x) (S.patch.L.val • v) = crossings c j x v := by
  unfold crossings
  rw [S.ratio.lift_embed]
  simp only [StepData.ratio, Pi.smul_apply, nsmul_eq_mul, S.sizes, Nat.cast_mul]
  rw [← mul_add, mul_comm (c.val : ℤ)]
  simp [Int.mul_ediv_mul_of_pos]

/-- Twist the positive bonds crossing one seam by the specified center element. -/
def seam (n : Side) (j : Axis) (z : G.El) (U : Config G n) : Config G n :=
  fun e => U e * z ^ crossings n j e.1 (step e.2)

theorem seam_expand (n : Side) (j : Axis) (z : G.El) (hz : ∀ y, Commute z y)
    (U : Config G n) (x : Site n) :
    expandAt x (seam n j z U) = gauge (fun v => z ^ (-crossings n j x v)) (expandAt x U) := by
  funext ⟨v,i⟩
  change _ * z ^ crossings n j (wrap n v + x) (step i) =
    z ^ (-crossings n j x v) * _ * (z ^ (-crossings n j x (v + step i)))⁻¹
  rw [((hz _).zpow_left _).eq, mul_assoc, ← zpow_neg, ← zpow_add, crossings_add]
  congr 2
  omega

theorem seam_travel (n : Side) (j : Axis) (z : G.El) (hz : ∀ y, Commute z y)
    (U : Config G n) (x : Site n) (w : Walk) :
    travel (seam n j z U) x w = travel U x w * z ^ crossings n j x (stop (0 : Cover) w) := by
  have hh := travel_gauge (fun v => z ^ (-crossings n j x v)) (expandAt x U) (0 : Cover) w
  rw [← seam_expand n j z hz, travel_at, travel_at] at hh
  simp only [zpow_neg, inv_inv] at hh
  simpa [crossings] using hh

theorem seam_winding (n : Side) (j : Axis) (z : G.El) (hz : ∀ y, Commute z y)
    (U : Config G n) (x : Site n) (w : Walk) (hw : stop (0 : Cover) w = n.val • step j) :
    travel (seam n j z U) x w = travel U x w * z := by
  rw [seam_travel n j z hz, hw]
  simp [crossings, Pi.smul_apply, Int.add_ediv_of_dvd_right]

theorem seam_bare (n : Side) (j : Axis) (z : G.El) (hz : ∀ y, Commute z y)
    (β : ℝ) (U : Config G n) : bare β (seam n j z U) = bare β U := by
  simp [bare, energy, faceValue, seam_travel n j z hz, crossings]

theorem seam_density (h : S.patch.Branches S.kernel G) (j : Axis) (z : G.El)
    (hz : ∀ y, Commute z y) (U : Config G f) (V : Config G c) (β : ℝ) :
    S.density β (seam f j z U) (seam c j z V) = S.density β U V := by
  let k (x : Site c) (v : Cover) := z ^ (-crossings f j (S.ratio.embed x) v)
  apply winding_density S h U (seam f j z U) k
    (fun e => z ^ crossings c j e.1 (step e.2))
  · intro x; simp [k, crossings]
  · intro x; exact seam_expand f j z hz U _
  · intro e v
    change (z ^ (-crossings f j _ _))⁻¹ * z ^ (-crossings f j _ _) = _
    rw [← zpow_neg, ← zpow_add, neg_neg, add_comm v, crossings_add,
      map_nsmul, wrap_step, add_comm (S.patch.L.val • step e.2), ← S.leap,
      crossings_embed]
    simp
  · intro e y; exact (hz y).zpow_left _

open MeasureTheory

theorem seam_haar (n : Side) (j : Axis) (z : G.El) :
    MeasurePreserving (seam n j z) (prior G n) (prior G n) :=
  measurePreserving_pi (fun _ : Edge (Site n) => G.probHaar) (fun _ => G.probHaar)
    (f := fun e u => u * z ^ crossings n j e.1 (step e.2))
    fun _ => measurePreserving_mul_right G.probHaar _

/-- Exact propagation of any twist-invariant scalar or vector source. -/
theorem seam_push {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (h : S.patch.Branches S.kernel G) (j : Axis) (z : G.El) (hz : ∀ y, Commute z y)
    (β : ℝ) (F : Config G f → X) (hF : ∀ U, F (seam f j z U) = F U) (V : Config G c) :
    S.push β F (seam c j z V) = S.push β F V := by
  let e := Homeomorph.mulRight (fun b : Edge (Site f) => z ^ crossings f j b.1 (step b.2))
  have he : MeasurableEmbedding (seam f j z) := e.measurableEmbedding
  unfold StepData.push
  rw [← (seam_haar f j z).integral_comp he (fun U => S.density β U (seam c j z V) • F U)]
  simp_rw [seam_density S h j z hz, hF]

/-- All selected October levels preserve the original center symmetry at every output. -/
theorem seam_history (A : History G) (h : A.Selected) (N p m : ℕ) (hm : m ≤ N)
    (j : Axis) (z : G.El) (hz : ∀ y, Commute z y) :
    ∀ U, (A.rep N p m).eval (seam (A.S.side m p) j z U) = (A.rep N p m).eval U := by
  induction hm using Nat.decreasingInduction with
  | self => rw [(h.starts N p).2]; exact seam_bare _ j z hz _
  | of_succ k hk ih =>
    rw [(h.steps N p k hk).1]
    exact seam_push _ (A.levels.blocks k p).branches j z hz _ _ ih

/-- Every signed source can be averaged over the two simultaneous seam assignments. -/
theorem seam_paired_integral {n : Side} (j : Axis) (z : G.El)
    (F : Config G n → ℝ) (hF : Integrable F (prior G n)) :
    (∫ U, (F U + F (seam n j z U)) / 2 ∂prior G n) = ∫ U, F U ∂prior G n := by
  let e := Homeomorph.mulRight (fun b : Edge (Site n) => z ^ crossings n j b.1 (step b.2))
  have he : MeasurableEmbedding (seam n j z) := e.measurableEmbedding
  have hcomp := (seam_haar n j z).integral_comp he F
  have hi := ((seam_haar n j z).integrable_comp_emb he).mpr hF
  change Integrable (fun U => F (seam n j z U)) (prior G n) at hi
  rw [integral_div, integral_add hF hi, hcomp]
  ring

/-- The same paired average vanishes for an odd number of center-odd marks
whenever their product reverses sign under the simultaneous seam. -/
theorem seam_odd_integral {n : Side} (j : Axis) (z : G.El)
    (F : Config G n → ℝ) (hF : Integrable F (prior G n))
    (ho : ∀ U, F (seam n j z U) = -F U) : (∫ U, F U ∂prior G n) = 0 := by
  rw [← seam_paired_integral j z F hF]
  simp [ho]

end OctoberRecovery
