import XuGap.WindowSlice
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Telescoping the height tensor in total variation

Every line gets its own variable. The order of the sum over the
height tuples and the absolute value is important here.
-/

noncomputable section
open scoped BigOperators
namespace XuGap.Measured.Window

variable {J H R : Type*} [Fintype J] [NormedField R]

def tensor (a : J → H → R) (c : J → H) : R := ∏ j, a j (c j)

variable [DecidableEq J]

theorem tensor_norm (t : J → Finset H) (a : J → H → R) :
    (∑ c ∈ Fintype.piFinset t, ‖tensor a c‖) = ∏ j, ∑ v ∈ t j, ‖a j v‖ := by
  rw [Finset.prod_univ_sum]
  simp only [tensor, norm_prod]

theorem tensor_le (t : J → Finset H) (a : J → H → R) {M : ℝ}
    (ha : ∀ j, (∑ v ∈ t j, ‖a j v‖) ≤ M) :
    (∑ c ∈ Fintype.piFinset t, ‖tensor a c‖) ≤ M ^ Fintype.card J := by
  rw [tensor_norm, ← Finset.card_univ, ← Finset.prod_const]
  exact Finset.prod_le_prod (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (fun j _ => ha j)

def changed (s : Finset J) (a b : J → H → R) (j : J) := if j ∈ s then a j else b j

def deltaAt (i : J) (s : Finset J) (a b : J → H → R) (j : J) (v : H) :=
  if j = i then a j v - b j v else changed s a b j v

theorem change_one (s : Finset J) (a b : J → H → R) (c : J → H) (i : J) (hi : i ∉ s) :
    tensor (changed (insert i s) a b) c - tensor (changed s a b) c =
    tensor (deltaAt i s a b) c := by
  have off : ∀ j ∈ Finset.univ.erase i, changed (insert i s) a b j (c j) =
      changed s a b j (c j) := by
    intro j hj
    simp only [changed, Finset.mem_insert, (Finset.mem_erase.mp hj).1, false_or]
  have off' : ∀ j ∈ Finset.univ.erase i, deltaAt i s a b j (c j) = changed s a b j (c j) := by
    intro j hj
    simp only [deltaAt, if_neg (Finset.mem_erase.mp hj).1]
  unfold tensor
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ (fun j => changed s a b j (c j)) (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ (fun j => deltaAt i s a b j (c j)) (Finset.mem_univ i),
      Finset.prod_congr rfl off, Finset.prod_congr rfl off']
  simp only [changed, Finset.mem_insert_self, if_true, hi, if_false, deltaAt, sub_mul]

theorem delta_cost (t : J → Finset H) (s : Finset J) (a b : J → H → R) {M e : ℝ}
    (he : 0 ≤ e) (ha : ∀ j, (∑ v ∈ t j, ‖a j v‖) ≤ M)
    (hb : ∀ j, (∑ v ∈ t j, ‖b j v‖) ≤ M)
    (hd : ∀ j, (∑ v ∈ t j, ‖a j v - b j v‖) ≤ e) (i : J) :
    (∑ c ∈ Fintype.piFinset t, ‖tensor (deltaAt i s a b) c‖) ≤
        e * M ^ (Fintype.card J - 1) := by
  rw [tensor_norm, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  refine mul_le_mul ?_ ?_ (Finset.prod_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => norm_nonneg _) he
  · simpa only [deltaAt, if_true] using hd i
  · rw [← Finset.card_univ, ← Finset.card_erase_of_mem (Finset.mem_univ i),
        ← Finset.prod_const]
    refine Finset.prod_le_prod (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) ?_
    intro j hj
    simp only [deltaAt, if_neg (Finset.mem_erase.mp hj).1, changed]
    split_ifs
    · exact ha j
    · exact hb j

#print axioms XuGap.Measured.Window.tensor
#print axioms XuGap.Measured.Window.tensor_norm
#print axioms XuGap.Measured.Window.tensor_le
#print axioms XuGap.Measured.Window.changed
#print axioms XuGap.Measured.Window.deltaAt
#print axioms XuGap.Measured.Window.change_one
#print axioms XuGap.Measured.Window.delta_cost

end XuGap.Measured.Window
