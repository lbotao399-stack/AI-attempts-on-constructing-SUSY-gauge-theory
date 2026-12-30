import XuGap.Sprint171MixedJet
import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.BigOperators

/-! One centered lift per relative placement. The root stays fixed. -/
noncomputable section
open Finset Filter Topology XuGap.Sprint110
namespace XuGap.Sprint171

def grid (n : ℕ) (s : Finset ℤ) : Finset (Point n) :=
  Fintype.piFinset fun _ : Fin n => Fintype.piFinset fun _ : Fin 3 => s

def box (n R : ℕ) := grid n (Icc (-(R : ℤ)) R)

/-- H is the half-period in cells. The positive endpoint is excluded. -/
def roster (n H : ℕ) := grid n (Ico (-(H : ℤ)) H)

variable {n R H : ℕ} {x : Point n}

theorem grid_card (n : ℕ) (s : Finset ℤ) : (grid n s).card = s.card ^ (3*n) := by
  simp only [grid, Fintype.card_piFinset_const, pow_mul]

theorem box_card (n R : ℕ) : (box n R).card = (2*R+1) ^ (3*n) := by
  rw [box, grid_card, Int.card_Icc]
  congr 1
  omega

theorem roster_card (n H : ℕ) : (roster n H).card = (2*H) ^ (3*n) := by
  rw [roster, grid_card, Int.card_Ico]
  congr 1
  omega

theorem in_box : x ∈ box n R ↔ ∀ b a, -(R : ℤ) ≤ x b a ∧ x b a ≤ R := by
  simp only [box, grid, Fintype.mem_piFinset, mem_Icc]

theorem in_roster : x ∈ roster n H ↔ ∀ b a, -(H : ℤ) ≤ x b a ∧ x b a < H := by
  simp only [roster, grid, Fintype.mem_piFinset, mem_Ico]

theorem fits (n : ℕ) (h : R < H) : box n R ⊆ roster n H := by
  intro x hx
  exact in_roster.mpr fun b a => by have := in_box.mp hx b a; omega

def cellCode (H : ℕ) (x : Point n) : Point n := fun b a => (x b a + H) % (2*(H : ℤ))

theorem distinct_cells (n H : ℕ) : Set.InjOn (cellCode H) (roster n H : Set (Point n)) := by
  intro x hx y hy he
  funext b a
  have h := congrFun (congrFun he b) a
  have hx' := in_roster.mp hx b a
  have hy' := in_roster.mp hy b a
  unfold cellCode at h
  rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)] at h
  omega

/-- Small total error controls every subwindow with the same onset.
The signed estimate controls the complex phase before taking norms. -/
theorem subwindow_estimate {α : Type*} {X : Finset α} {T : α → ℂ} {p : ℂ} {δ : ℝ}
    (he : ∑ x ∈ X, ‖T x - p‖ < δ) (Y : Finset α) (hy : Y ⊆ X) :
    ‖(∑ x ∈ Y, T x) - Y.card • p‖ < δ ∧
    (Y.card : ℝ) * ‖p‖ - δ < ‖∑ x ∈ Y, T x‖ ∧
    ‖∑ x ∈ Y, T x‖ ≤ ∑ x ∈ Y, ‖T x‖ ∧
    ∑ x ∈ Y, ‖T x‖ < (Y.card : ℝ) * ‖p‖ + δ := by
  have h : ∑ x ∈ Y, ‖T x - p‖ < δ :=
    lt_of_le_of_lt (sum_le_sum_of_subset_of_nonneg hy fun _ _ _ => norm_nonneg _) he
  have hs := lt_of_le_of_lt (norm_sum_le Y (fun x => T x - p)) h
  rw [sum_sub_distrib, sum_const] at hs
  refine ⟨hs, ?_, norm_sum_le Y T, ?_⟩
  · have hb := norm_sub_norm_le (Y.card • p) (∑ x ∈ Y, T x)
    rw [norm_sub_rev, nsmul_eq_mul, norm_mul, Complex.norm_natCast] at hb
    rw [nsmul_eq_mul] at hs
    linarith
  · have ht : ∑ x ∈ Y, ‖T x‖ ≤ ∑ x ∈ Y, (‖T x - p‖ + ‖p‖) := by
      apply sum_le_sum
      intro x _
      simpa only [sub_add_cancel] using norm_add_le (T x - p) p
    rw [sum_add_distrib, sum_const, nsmul_eq_mul] at ht
    linarith

end XuGap.Sprint171

#print axioms XuGap.Sprint171.grid_card
#print axioms XuGap.Sprint171.box_card
#print axioms XuGap.Sprint171.roster_card
#print axioms XuGap.Sprint171.in_box
#print axioms XuGap.Sprint171.in_roster
#print axioms XuGap.Sprint171.fits
#print axioms XuGap.Sprint171.distinct_cells
#print axioms XuGap.Sprint171.subwindow_estimate
