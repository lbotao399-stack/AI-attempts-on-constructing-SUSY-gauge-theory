-- SPDX-License-Identifier: Apache-2.0
import YM.Branch.Pick

/-! Sum the axial edge estimate over every possible root before choosing one. -/
set_option autoImplicit false
noncomputable section
namespace OctoberRecovery
open YM YM.Axial YM.Lattice YM.Wilson Function Finset

private theorem faces_axis_slab {G : Gauge} (j : Axis) (r : ℕ) (o : Cover)
    (U : CoverConfig G) : faces (slab r o [j]) U = 0 := by
  unfold faces
  apply sum_eq_zero
  intro x hx
  unfold field
  apply sum_eq_zero
  intro axes _
  unfold face
  apply if_neg
  intro hall
  have axis (k : Axis) (h : x + step k ∈ slab r o [j]) : k = j := by
    by_contra ne
    have out : k ∉ [j] := by simpa using ne
    have h1 := (slab_iff.mp h).2 k out
    have h0 := (slab_iff.mp hx).2 k out
    simp [← h0] at h1
  have h1 := axis axes.1.1 (hall _ (by simp [square_corners]))
  have h2 := axis axes.1.2 (hall _ (by simp [square_corners]))
  exact (ne_of_lt axes.2) (h1.trans h2.symm)

theorem slab_root_sum {G : Gauge} (l : List Axis) (r : ℕ) (o : Cover) (U : CoverConfig G)
    (hl : l.Nodup) (ho : o ∈ box r) :
    ((slab r o l).card : ℝ) = ((layers r).card : ℝ) ^ l.length ∧
    (∑ x ∈ slab r o l, edges (slab r o l) (gauge (traveller l U x) U)) ≤
      ((layers r).card : ℝ) ^ l.length * (4 * ((l.length - 1 : ℕ) : ℝ) * (layers r).card * faces (slab r o l) U) := by
  classical
  induction l using List.reverseRecOn generalizing o with
  | nil =>
    have single : slab r o [] = {o} := by
      ext x
      simp only [slab_iff, List.not_mem_nil, not_false_eq_true, true_imp_iff, mem_singleton]
      exact ⟨fun h => funext h.2, fun h => ⟨h.symm ▸ ho, congr_fun h⟩⟩
    have noedge (i : Axis) : o + step i ≠ o := by
      intro h
      have eq := congr_fun h i
      simp at eq
    simp [single, edges, perEdge, noedge]
  | append_singleton l j ih =>
    obtain ⟨hn, _, hd⟩ := List.nodup_append.mp hl
    have hj : j ∉ l := fun h => hd j h j (by simp) rfl
    let X := slab r o (l ++ [j])
    let C := fun z => slab r (update o j z) l
    let L : ℝ := (layers r).card
    have hL : 0 ≤ L := Nat.cast_nonneg _
    have counts (z : ℤ) (hz : z ∈ layers r) : ((C z).card : ℝ) = L ^ l.length :=
      (ih (update o j z) hn (update_box ho hz j)).1
    have countX : ((slab r o (l ++ [j])).card : ℝ) = L ^ l.length * L := by
      have s := slab_sum r o hj (fun _ => (1 : ℝ))
      simp only [sum_const, nsmul_eq_mul, mul_one] at s
      rw [s, sum_congr rfl (fun z hz => counts z hz)]
      simp [L, mul_comm]
    constructor
    · simpa [L, pow_succ] using countX
    · rw [slab_sum r o hj]
      let A : ℝ := 4 * ((l.length - 1 : ℕ) : ℝ) * L
      have each (z : ℤ) (hz : z ∈ layers r) :
          (∑ x ∈ C z, edges X (gauge (traveller (l ++ [j]) U x) U)) ≤
          L * (L ^ l.length * (A * faces (C z) U) + L ^ l.length * (4 * faces X U)) := by
        calc
          _ ≤ ∑ x ∈ C z, L * (edges (C z) (gauge (traveller l U x) U) + 4 * faces X U) :=
            sum_le_sum fun x hx => total_slab hj hn hx hz
          _ = L * ((∑ x ∈ C z, edges (C z) (gauge (traveller l U x) U)) +
              L ^ l.length * (4 * faces X U)) := by
            rw [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul, counts z hz]
          _ ≤ _ := mul_le_mul_of_nonneg_left
            (add_le_add_left (ih (update o j z) hn (update_box ho hz j)).2 _) hL
      have hf := faces_pins (r:=r) (o:=o) hj U
      have ha : 0 ≤ L * L ^ l.length * A := by dsimp [A]; positivity
      calc
        _ ≤ ∑ z ∈ layers r, L * (L ^ l.length * (A * faces (C z) U) +
              L ^ l.length * (4 * faces X U)) := sum_le_sum each
        _ = (L * L ^ l.length * A) * (∑ z ∈ layers r, faces (C z) U)
              + L * (L * L ^ l.length * (4 * faces X U)) := by
          simp_rw [mul_add]
          rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_sum]
          congr 1
          · exact sum_congr rfl fun _ _ => by ring
          · dsimp [L]; ring
        _ ≤ (L * L ^ l.length * A) * faces X U + L * (L * L ^ l.length * (4 * faces X U)) :=
          add_le_add_left (mul_le_mul_of_nonneg_left hf ha) _
        _ = _ := by
          by_cases empty : l = []
          · subst l
            simp [X, A, faces_axis_slab]
          · have pred : l.length - 1 + 1 = l.length := by
              have pos := List.length_pos_iff.mpr empty
              omega
            have cast : ((l.length - 1 : ℕ) : ℝ) = (l.length : ℝ) - 1 := by
              have eq : ((l.length - 1 : ℕ) : ℝ) + 1 = (l.length : ℝ) := by exact_mod_cast pred
              linarith
            simp [X, A, L, pow_succ, cast]
            ring

theorem recovered_axial_existence {G : Gauge} (l : List Axis) (r : ℕ) (o : Cover)
    (U : CoverConfig G) (hl : l.Nodup) (ho : o ∈ box r) :
    ∃ x ∈ slab r o l, edges (slab r o l) (gauge (traveller l U x) U) ≤
      4 * (l.length : ℝ) * (layers r).card * faces (slab r o l) U := by
  classical
  obtain ⟨card, total⟩ := slab_root_sum l r o U hl ho
  have mem : o ∈ slab r o l := slab_iff.mpr ⟨ho, fun _ _ => rfl⟩
  by_contra! all
  have strict := Finset.sum_lt_sum_of_nonempty ⟨o, mem⟩ (fun x hx => all x hx)
  rw [sum_const, nsmul_eq_mul, card] at strict
  apply (not_lt_of_ge (total.trans ?_)) strict
  gcongr
  · exact faces_nonneg _ _
  · exact_mod_cast Nat.sub_le l.length 1

/-- The rejected roots for any one order occupy at most three quarters of the box. -/
theorem rejected_axial_roots {G : Gauge} (o : Lattice.Order) (r : ℕ) (U : CoverConfig G) :
    4 * (((box r).filter (fun x =>
      16 * (layers r).card * faces (box r) U <
        edges (box r) (gauge (traveller (allAxes o) U x) U))).card : ℝ)
      ≤ 3 * ((box r).card : ℝ) := by
  classical
  have full : slab r 0 (allAxes o) = box r := by
    ext y
    have covers (i : Axis) : i ∈ allAxes o :=
      List.mem_map.mpr ⟨o.symm i, List.mem_finRange _, o.apply_symm_apply i⟩
    simp [slab_iff, covers]
  obtain ⟨card, total⟩ := slab_root_sum (allAxes o) r 0 U
    ((List.nodup_finRange _).map o.injective) (center_box r)
  rw [full] at card total
  rw [← card, show (allAxes o).length = 4 by simp [allAxes]] at total
  let cost := fun x => edges (box r) (gauge (traveller (allAxes o) U x) U)
  let f : ℝ := (layers r).card * faces (box r) U
  let bad := (box r).filter fun x => 16 * f < cost x
  have bound : (∑ x ∈ box r, cost x) ≤ ((box r).card : ℝ) * (12 * f) := by
    norm_num at total
    simpa only [cost, f, mul_assoc] using total
  have nonneg (x : Cover) : 0 ≤ cost x := by
    unfold cost edges
    refine sum_nonneg fun y _ => sum_nonneg fun i _ => ?_
    unfold perEdge
    split
    · exact G.chord_nonneg _
    · rfl
  have under : (∑ x ∈ bad, cost x) ≤ ∑ x ∈ box r, cost x :=
    sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun x _ _ => nonneg x)
  have goal : 4 * (bad.card : ℝ) ≤ 3 * ((box r).card : ℝ) := by
    by_cases haveBad : bad.Nonempty
    · have strict := sum_lt_sum_of_nonempty haveBad (fun x hx => (mem_filter.mp hx).2)
      change (∑ _x ∈ bad, 16 * f) < ∑ x ∈ bad, cost x at strict
      rw [sum_const, nsmul_eq_mul] at strict
      have less := strict.trans_le (under.trans bound)
      by_contra! opp
      have hf : 0 ≤ f := mul_nonneg (Nat.cast_nonneg _) (faces_nonneg _ _)
      nlinarith only [less, mul_nonneg (sub_nonneg.mpr (le_of_lt opp)) hf]
    · simp [not_nonempty_iff_eq_empty.mp haveBad]
  simpa [bad, f, cost, mul_assoc] using goal

#print axioms slab_root_sum
#print axioms recovered_axial_existence
#print axioms rejected_axial_roots
end OctoberRecovery
