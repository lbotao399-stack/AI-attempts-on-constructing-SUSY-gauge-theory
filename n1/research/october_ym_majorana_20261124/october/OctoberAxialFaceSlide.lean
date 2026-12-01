-- SPDX-License-Identifier: Apache-2.0
import YM.Branch.Slide

/-! Bound the change of axial edge cost by charging each transverse plaquette once. -/
set_option autoImplicit false
noncomputable section
namespace OctoberRecovery
open YM YM.Axial YM.Lattice YM.Wilson Finset Function
variable {G : Gauge}

private theorem incident_face (U : CoverConfig G) {x i j} (ne : i ≠ j)
    (X : Finset Cover) (hx : x ∈ X) (hi : x+step i ∈ X) (hj : x+step j ∈ X)
    (hij : x+step i+step j ∈ X) :
    G.chord (travel U x (square i j)) = face X U x (PlaqAxes.ordered i j ne) := by
  rcases lt_or_gt_of_ne ne with h | h
  · simp [face, PlaqAxes.ordered, h.le, square_corners, hx, hi, hj, hij, faceValue]
  · have hji : x+step j+step i ∈ X := by rwa [add_right_comm]
    have hrev : travel U x (square j i) = (travel U x (square i j))⁻¹ :=
      oriented_swap (posDir i) (posDir j) x U
    simp [face, PlaqAxes.ordered, h.le, square_corners, hx, hi, hj, hji, faceValue, hrev]

theorem transverse_face_slide (r : ℕ) (o : Cover) {l j} (hj : j ∉ l) (U : CoverConfig G)
    (hs : ∀ x ∈ slab r o (l++[j]), x+step j ∈ slab r o (l++[j]) → U (x,j) = 1)
    {z : ℤ} (hz : z ∈ layers r) (ht : z+1 ∈ layers r) :
    |edges (slab r (update o j (z+1)) l) U - edges (slab r (update o j z) l) U|
      ≤ ∑ x ∈ slab r (update o j z) l, field (slab r o (l++[j])) U x := by
  classical
  let X := slab r o (l++[j])
  let P := slab r (update o j z) l
  let Q := slab r (update o j (z+1)) l
  have image_eq : P.image (·+step j) = Q := by
    simpa only [add_sub_cancel_left, one_smul] using
      (slab_update_image (r:=r) (o:=o) hj _ _ hz ht)
  have mem (x : Cover) : x+step j ∈ Q ↔ x ∈ P := by rw [← image_eq]; simp
  have hp : P ⊆ X := fun _ h => ((lower_pin hj _).mp h).1
  have hq : Q ⊆ X := fun _ h => ((lower_pin hj _).mp h).1
  have translated (f : Cover → ℝ) : (∑ x ∈ Q, f x) = ∑ x ∈ P, f (x+step j) := by
    rw [← image_eq, Finset.sum_image]; simp
  change |edges Q U - edges P U| ≤ _
  unfold edges
  rw [translated, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x hx => ?_)
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  let cost := fun i => |perEdge Q U (x + step j) i - perEdge P U x i|
  let active := univ.filter fun i : Axis => x + step i ∈ P
  have none (i : Axis) (h : i ∉ active) : cost i = 0 := by
    have hi : x+step i ∉ P := fun a => h (mem_filter.mpr ⟨mem_univ _,a⟩)
    have hi' : x+step j+step i ∉ Q := by rw [add_right_comm,mem]; exact hi
    simp [cost,perEdge,hi,hi']
  have restrict : ∑ i ∈ active, cost i = ∑ i, cost i :=
    sum_subset (subset_univ _) fun i _ h => none i h
  change (∑ i, cost i) ≤ _
  rw [← restrict, ← sum_attach active]
  let plane (i : {i // i ∈ active}) : PlaqAxes := PlaqAxes.ordered i.val j
    (axis_orthogonal hx (mem_filter.mp i.property).2 hj rfl)
  have inj : Function.Injective plane := by
    intro i k h
    have mins := congrArg (fun p : PlaqAxes => p.val.1) h
    have maxs := congrArg (fun p : PlaqAxes => p.val.2) h
    change min i.val j = min k.val j at mins
    change max i.val j = max k.val j at maxs
    apply Subtype.ext
    rcases le_total i.val j with hi|hi <;> rcases le_total k.val j with hk|hk
    · simpa only [min_eq_left hi, min_eq_left hk] using mins
    · rw [min_eq_left hi, min_eq_right hk] at mins
      rw [max_eq_right hi, max_eq_left hk] at maxs
      exact mins.trans maxs
    · rw [min_eq_right hi, min_eq_left hk] at mins
      rw [max_eq_left hi, max_eq_right hk] at maxs
      exact maxs.trans mins
    · simpa only [max_eq_left hi, max_eq_left hk] using maxs
  have each (i : {i // i ∈ active}) : cost i.val ≤ face X U x (plane i) := by
    have hi := (mem_filter.mp i.property).2
    have hi' := (mem (x+step i.val)).mpr hi
    have top : x+step j+step i.val ∈ Q := by rwa [add_right_comm]
    simp only [cost,perEdge,if_pos hi,if_pos top]
    have ne := axis_orthogonal hx hi hj rfl
    rw [← incident_face U ne X (hp hx) (hp hi) (hq ((mem x).mpr hx)) (hq hi')]
    exact variation U (hs _ (hp hx) (hq ((mem x).mpr hx))) (hs _ (hp hi) (hq hi'))
  calc
    _ ≤ ∑ i ∈ active.attach, face X U x (plane i) := sum_le_sum fun i _ => each i
    _ = ∑ p ∈ active.attach.image plane, face X U x p := (sum_image (fun a _ b _ h => inj h)).symm
    _ ≤ field X U x := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => face_nonneg ..

theorem recovered_slide_le (r : ℕ) (o : Cover) {l j} (hj : j ∉ l) (U : CoverConfig G)
    (hs : ∀ x ∈ slab r o (l++[j]), x+step j ∈ slab r o (l++[j]) → U (x,j) = 1)
    {z : ℤ} (hz : z ∈ layers r) (ht : z+1 ∈ layers r) :
    |edges (slab r (update o j (z+1)) l) U - edges (slab r (update o j z) l) U|
      ≤ 4 * ∑ x ∈ slab r (update o j z) l, field (slab r o (l++[j])) U x := by
  have h := transverse_face_slide r o hj U hs hz ht
  linarith [abs_nonneg (edges (slab r (update o j (z+1)) l) U - edges (slab r (update o j z) l) U)]

#print axioms transverse_face_slide
#print axioms recovered_slide_le
end OctoberRecovery
