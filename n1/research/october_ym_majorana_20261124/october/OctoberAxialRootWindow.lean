-- SPDX-License-Identifier: Apache-2.0
import OctoberAxialWindow
import YM.Branch.Pick

/-! Curvature seen from a specified root of the original October axial frame. -/
set_option autoImplicit false
noncomputable section
namespace OctoberRecovery
open YM YM.Axial YM.Lattice YM.Wilson Function Finset

theorem rooted_slab_cuts {G : Gauge} {r o l j z} {U : CoverConfig G} (hj : j ∉ l)
    (hl : List.Nodup l) {p} (hp : p ∈ slab r (update o j z) l) (hz : z ∈ layers r) :
    edges (slab r o (l++[j])) (gauge (traveller (l++[j]) U p) U) ≤
      ((layers r).card : ℝ) * edges (slab r (update o j z) l) (gauge (traveller l U p) U) +
      ∑ k ∈ layers r, (if k < z then (((layers r).filter (· ≤ k)).card : ℝ) else
        (((layers r).filter (k < ·)).card : ℝ)) *
        ∑ x ∈ slab r (update o j k) l, field (slab r o (l++[j])) U x := by
  classical
  let X := slab r o (l++[j])
  let C := fun k => slab r (update o j k) l
  let V := gauge (traveller (l++[j]) U p) U
  have hv (x) (hx : x ∈ X) (_ : x+step j ∈ X) : V (x,j)=1 := vertical hj hl hx hp U
  have slice (x i k) (hx : x ∈ C k) : perEdge X V x i = perEdge (C k) V x i := by
    unfold perEdge; split_ifs with h h' h'
    · rfl
    · have ha := (lower_pin hj _).mp hx
      by_cases hy : i=j
      · subst i; rw [hv _ ha.1 h, G.chord_one]
      exact False.elim (h' ((lower_pin hj _).mpr ⟨h,by simp [Ne.symm hy,ha.2]⟩))
    · exact False.elim (h ((lower_pin hj _).mp h').1)
    · rfl
  have total : edges X V = ∑ v ∈ layers r, edges (C v) V := by
    unfold edges X
    rw [slab_sum r o hj]
    exact sum_congr rfl fun k _ => sum_congr rfl fun x hx => sum_congr rfl fun i _ => slice x i k hx
  have base : edges (C z) V = edges (C z) (gauge (traveller l U p) U) := by
    have local_eq (i) (hi : i ∈ C z) : traveller (l++[j]) U p i = traveller l U p i := by
      rw [traveller,axisRoute_append]
      simp only [axisRoute,List.flatMap_cons,List.flatMap_nil,List.append_nil]
      rw [((lower_pin hj _).mp hi).2,((lower_pin hj _).mp hp).2,sub_self]
      simp [straight,traveller,axisRoute]
    refine sum_congr rfl fun x hx => sum_congr rfl fun i _ => ?_
    unfold perEdge; split_ifs with hi
    · simp only [V,Lattice.gauge,local_eq x hx,local_eq _ hi]
    · rfl
  let F := fun k => ∑ x ∈ C k, field X U x
  let cross := fun v k : ℤ => if k < z then v ≤ k else k < v
  have each (v : ℤ) (hv' : v ∈ layers r) :
      edges (C v) V ≤ edges (C z) V + ∑ k ∈ layers r, (if cross v k then F k else 0) := by
    have toward {a b : ℤ} (ha : a ∈ layers r) (hb : b ∈ layers r) (hab : a ≤ b) :
        |edges (C a) V - edges (C b) V| ≤ ∑ k ∈ Ico a b, F k := by
      have h := axial_window_cuts hj V hv ha hb hab
      simpa only [F,C,X,V,field,face_gauge_symm] using h
    have cuts : (layers r).filter (cross v) = Ico (min v z) (max v z) := by
      ext k
      simp only [mem_filter, mem_Ico]
      have a := mem_Icc.mp hv'
      have b := mem_Icc.mp hz
      change (k ∈ Icc (-(r:ℤ)) (r:ℤ) ∧ (if k < z then v ≤ k else k < v)) ↔ _
      rw [mem_Icc]
      split <;> omega
    rw [← sum_filter, cuts]
    rcases le_total v z with h|h
    · rw [min_eq_left h, max_eq_right h]
      linarith [(abs_le.mp (toward hv' hz h)).2]
    · rw [min_eq_right h, max_eq_left h]
      linarith [(abs_le.mp (toward hz hv' h)).1]
  change edges X V ≤ _
  rw [total, ← base]
  refine (sum_le_sum each).trans_eq ?_
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, sum_comm (f := fun v k =>
    if cross v k then F k else 0)]
  congr 1
  apply sum_congr rfl
  intro k _
  by_cases h : k < z <;> simp [cross,h,← sum_filter, F,C,X]

theorem recovered_total_slab {G : Gauge} {r o l j z} {U : CoverConfig G}
    (hj : j ∉ l) (hl : List.Nodup l) {p} (hp : p ∈ slab r (update o j z) l)
    (hz : z ∈ layers r) :
    edges (slab r o (l++[j])) (gauge (traveller (l++[j]) U p) U) ≤
      ((layers r).card:ℝ) * (edges (slab r (update o j z) l) (gauge (traveller l U p) U)
        + 4 * faces (slab r o (l++[j])) U) := by
  classical
  let X := slab r o (l++[j])
  have h := rooted_slab_cuts (U:=U) hj hl hp hz
  apply h.trans
  rw [mul_add]
  apply add_le_add_right
  have F (k : ℤ) : 0 ≤ ∑ x ∈ slab r (update o j k) l, field X U x :=
    sum_nonneg fun _ _ => field_nonneg ..
  calc
    _ ≤ ∑ k ∈ layers r, ((layers r).card : ℝ) *
        ∑ x ∈ slab r (update o j k) l, field X U x := by
      apply sum_le_sum
      intro k _
      apply mul_le_mul_of_nonneg_right _ (F k)
      split <;> exact_mod_cast card_le_card (filter_subset ..)
    _ = ((layers r).card : ℝ) * faces X U := by
      change _ = _ * ∑ x ∈ slab r o (l++[j]), field X U x
      rw [slab_sum r o hj, mul_sum]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      change faces X U ≤ 4 * faces X U
      linarith [faces_nonneg X U]

#print axioms recovered_total_slab
#print axioms rooted_slab_cuts
end OctoberRecovery
