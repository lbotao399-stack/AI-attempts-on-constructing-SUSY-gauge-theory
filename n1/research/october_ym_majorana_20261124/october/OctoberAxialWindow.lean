-- SPDX-License-Identifier: Apache-2.0
import OctoberAxialFaceSlide

/-! Localize the October axial window bound to the cuts separating its endpoints. -/
set_option autoImplicit false
noncomputable section
namespace OctoberRecovery
open YM YM.Axial YM.Lattice YM.Wilson Finset Function

private theorem telescope_on_cuts (f : ℤ → ℝ) (u v : ℤ) (h : u ≤ v) :
    ∑ k ∈ Ico u v, (f k - f (k+1)) = f u - f v := by
  induction v, h using Int.leInduction with
  | base => simp
  | succ k hk ih =>
    rw [show Ico u (k+1) = insert k (Ico u k) by ext; simp; omega,
      sum_insert (by simp), ih]
    ring

theorem axial_window_cuts {G : Gauge} {r o l j} (hj : j ∉ l) (U : CoverConfig G)
    (hs : ∀ x ∈ slab r o (l++[j]), x+step j ∈ slab r o (l++[j]) → U (x,j) = 1)
    {u v : ℤ} (hu : u ∈ layers r) (hv : v ∈ layers r) (h : u ≤ v) :
    |edges (slab r (update o j u) l) U - edges (slab r (update o j v) l) U| ≤
      ∑ k ∈ Ico u v, ∑ x ∈ slab r (update o j k) l, field (slab r o (l++[j])) U x := by
  let E := fun z => edges (slab r (update o j z) l) U
  change |E u - E v| ≤ _
  rw [← telescope_on_cuts E u v h]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk => ?_)
  obtain ⟨hu', hv'⟩ := mem_Ico.mp hk
  have lo := (mem_Icc.mp hu).1
  have hi := (mem_Icc.mp hv).2
  rw [abs_sub_comm]
  exact transverse_face_slide r o hj U hs (mem_Icc.mpr ⟨by omega, by omega⟩)
    (mem_Icc.mpr ⟨by omega, by omega⟩)

theorem recovered_window_le {G : Gauge} {r o l j} (hj : j ∉ l) (U : CoverConfig G)
    (hs : ∀ x ∈ slab r o (l++[j]), x+step j ∈ slab r o (l++[j]) → U (x,j) = 1)
    {z u : ℤ} (hz : z ∈ layers r) (hu : u ∈ layers r) :
    |edges (slab r (update o j z) l) U - edges (slab r (update o j u) l) U|
      ≤ 4 * faces (slab r o (l++[j])) U := by
  let C := fun k => slab r (update o j k) l
  let X := slab r o (l++[j])
  have ordered {a b : ℤ} (ha : a ∈ layers r) (hb : b ∈ layers r) (hab : a ≤ b) :
      |edges (C a) U - edges (C b) U| ≤ faces X U := by
    have sub : Ico a b ⊆ layers r := by
      intro k hk
      exact mem_Icc.mpr ⟨(mem_Icc.mp ha).1.trans (mem_Ico.mp hk).1,
        (mem_Ico.mp hk).2.le.trans (mem_Icc.mp hb).2⟩
    refine (axial_window_cuts hj U hs ha hb hab).trans ?_
    change _ ≤ ∑ x ∈ slab r o (l++[j]), field X U x
    rw [slab_sum r o hj]
    exact sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => sum_nonneg fun _ _ => field_nonneg ..)
  have bound : |edges (C z) U - edges (C u) U| ≤ faces X U := by
    rcases le_total z u with h | h
    · exact ordered hz hu h
    · rw [abs_sub_comm]; exact ordered hu hz h
  change _ ≤ 4 * faces X U
  linarith [faces_nonneg X U]

/-- Sum over both endpoint layers of one fixed axially gauged field. -/
theorem axial_window_pair_sum {G : Gauge} {r o l j} (hj : j ∉ l) (U : CoverConfig G)
    (hs : ∀ x ∈ slab r o (l++[j]), x+step j ∈ slab r o (l++[j]) → U (x,j) = 1) :
    (∑ u ∈ layers r, ∑ v ∈ layers r,
      |edges (slab r (update o j u) l) U - edges (slab r (update o j v) l) U|) ≤
    ∑ k ∈ layers r, 2 * (((layers r).filter (· ≤ k)).card : ℝ) *
      (((layers r).filter (k < ·)).card : ℝ) *
      ∑ x ∈ slab r (update o j k) l, field (slab r o (l++[j])) U x := by
  classical
  let S := layers r
  let E := fun k => edges (slab r (update o j k) l) U
  let F := fun k => ∑ x ∈ slab r (update o j k) l, field (slab r o (l++[j])) U x
  let left := fun u k : ℤ => if u ≤ k then (1 : ℝ) else 0
  let right := fun v k : ℤ => if k < v then (1 : ℝ) else 0
  let part := fun u v k => left u k * right v k * F k
  have ordered {u v : ℤ} (hu : u ∈ S) (hv : v ∈ S) (h : u ≤ v) :
      |E u - E v| ≤ ∑ k ∈ S, part u v k := by
    have cut : S.filter (fun k => u ≤ k ∧ k < v) = Ico u v := by
      ext k
      simp only [mem_filter, mem_Ico, and_iff_right_iff_imp]
      intro ⟨a,b⟩
      exact mem_Icc.mpr ⟨(mem_Icc.mp hu).1.trans a, b.le.trans (mem_Icc.mp hv).2⟩
    have eq : (∑ k ∈ Ico u v, F k) = ∑ k ∈ S, part u v k := by
      rw [← cut, sum_filter]
      apply sum_congr rfl
      intro k _
      by_cases a : u ≤ k <;> by_cases b : k < v <;> simp [part, left, right, a, b]
    exact (axial_window_cuts hj U hs hu hv h).trans_eq eq
  have pn (u v k) : 0 ≤ part u v k := by
    have hf : 0 ≤ F k := sum_nonneg fun _ _ => field_nonneg ..
    dsimp only [part, left, right]
    split <;> split <;> simp [hf]
  have both (u v : ℤ) (hu : u ∈ S) (hv : v ∈ S) :
      |E u - E v| ≤ ∑ k ∈ S, (part u v k + part v u k) := by
    rw [sum_add_distrib]
    rcases le_total u v with h | h
    · exact (ordered hu hv h).trans (le_add_of_nonneg_right (sum_nonneg fun k _ => pn v u k))
    · rw [abs_sub_comm]
      exact (ordered hv hu h).trans (le_add_of_nonneg_left (sum_nonneg fun k _ => pn u v k))
  have one (k : ℤ) : (∑ u ∈ S, ∑ v ∈ S, part u v k) =
      ((S.filter (· ≤ k)).card : ℝ) * ((S.filter (k < ·)).card : ℝ) * F k := by
    have a : (∑ u ∈ S, left u k) = ((S.filter (· ≤ k)).card : ℝ) := by
      simp [left, sum_boole]
    have b : (∑ v ∈ S, right v k) = ((S.filter (k < ·)).card : ℝ) := by
      simp [right, sum_boole]
    rw [← a, ← b, sum_mul, sum_mul]
    exact sum_congr rfl fun u _ => by simp [part, mul_sum, sum_mul]
  change (∑ u ∈ S, ∑ v ∈ S, |E u - E v|) ≤ _
  calc
    _ ≤ ∑ u ∈ S, ∑ v ∈ S, ∑ k ∈ S, (part u v k + part v u k) :=
      sum_le_sum fun u hu => sum_le_sum fun v hv => both u v hu hv
    _ = ∑ k ∈ S, ∑ u ∈ S, ∑ v ∈ S, (part u v k + part v u k) := by
      calc
        _ = ∑ u ∈ S, ∑ k ∈ S, ∑ v ∈ S, (part u v k + part v u k) :=
          sum_congr rfl fun _ _ => sum_comm
        _ = _ := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro k _
      simp_rw [sum_add_distrib]
      rw [sum_comm (f := fun u v => part v u k), one, ← two_mul]
      ring

#print axioms axial_window_pair_sum
#print axioms axial_window_cuts
#print axioms recovered_window_le
end OctoberRecovery
