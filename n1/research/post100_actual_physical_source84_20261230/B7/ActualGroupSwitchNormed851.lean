import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic

namespace XuGap.ActualGroupSwitch851
open scoped BigOperators
variable {G : Type} [Fintype G] [DecidableEq G]
variable {R : Type} [NormedRing R]

noncomputable def switchMul (f g : Finset G → R) (D : Finset G) : R :=
  ∑ A : Finset G, ∑ B : Finset G, if A ∪ B = D then f A * g B else 0

noncomputable def switchNorm (w : ℝ) (f : Finset G → R) : ℝ :=
  ∑ D : Finset G, w^D.card * ‖f D‖

omit [Fintype G] in
theorem weight_union (w : ℝ) (hw : 1 ≤ w) (A B : Finset G) :
    w^(A ∪ B).card ≤ w^A.card * w^B.card := by
  rw [← pow_add]
  exact pow_le_pow_right₀ hw (Finset.card_union_le A B)

theorem norm_mul (w : ℝ) (hw : 1 ≤ w) (f g : Finset G → R) :
    switchNorm w (switchMul f g) ≤ switchNorm w f * switchNorm w g := by
  have hw0 : 0 ≤ w := le_trans (by norm_num) hw
  unfold switchNorm switchMul
  calc
    _ ≤ ∑ D : Finset G, ∑ A : Finset G, ∑ B : Finset G,
          if A ∪ B = D then w^D.card * (‖f A‖ * ‖g B‖) else 0 := by
      apply Finset.sum_le_sum
      intro D _
      calc
        _ ≤ w^D.card * ∑ A : Finset G, ‖∑ B : Finset G, if A ∪ B = D then f A * g B else 0‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg hw0 _)
        _ ≤ w^D.card * ∑ A : Finset G, ∑ B : Finset G, ‖if A ∪ B = D then f A * g B else 0‖ := by
          apply mul_le_mul_of_nonneg_left _ (pow_nonneg hw0 _)
          exact Finset.sum_le_sum fun A _ => norm_sum_le _ _
        _ ≤ _ := by
          simp only [Finset.mul_sum]
          apply Finset.sum_le_sum
          intro A _
          apply Finset.sum_le_sum
          intro B _
          split_ifs with h
          · exact mul_le_mul_of_nonneg_left (norm_mul_le _ _) (pow_nonneg hw0 _)
          · simp
    _ = ∑ A : Finset G, ∑ B : Finset G, w^(A ∪ B).card * (‖f A‖ * ‖g B‖) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro A _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro B _
      simp
    _ ≤ ∑ A : Finset G, ∑ B : Finset G, (w^A.card * ‖f A‖) * (w^B.card * ‖g B‖) := by
      apply Finset.sum_le_sum
      intro A _
      apply Finset.sum_le_sum
      intro B _
      calc
        _ ≤ (w^A.card * w^B.card) * (‖f A‖ * ‖g B‖) :=
          mul_le_mul_of_nonneg_right (weight_union w hw A B) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        _ = _ := by ring
    _ = _ := by
      simp only [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_comm

omit [DecidableEq G] in
theorem extraction (w : ℝ) (hw : 1 ≤ w) (f : Finset G → R) (D : Finset G) :
    w^D.card * ‖f D‖ ≤ switchNorm w f := by
  unfold switchNorm
  exact Finset.single_le_sum (fun E _ => mul_nonneg (pow_nonneg (le_trans (by norm_num) hw) _) (norm_nonneg _)) (Finset.mem_univ D)

noncomputable def evalSwitch (f : Finset G → R) (E : Finset G) : R :=
  ∑ D : Finset G, if D ⊆ E then f D else 0

def diffEval (F : Finset G → R) : List G → Finset G → R
  | [], E => F E
  | i :: xs, E => diffEval F xs (insert i E) - diffEval F xs E

theorem diff_exact (f : Finset G → R) (xs : List G) (E : Finset G)
    (hn : xs.Nodup) (hd : Disjoint xs.toFinset E) :
    diffEval (evalSwitch f) xs E =
      ∑ D : Finset G, if xs.toFinset ⊆ D ∧ D ⊆ xs.toFinset ∪ E then f D else 0 := by
  induction xs generalizing E with
  | nil => simp [diffEval,evalSwitch]
  | cons i xs ih =>
    obtain ⟨hi,hn⟩ := List.nodup_cons.mp hn
    have hix : i ∉ xs.toFinset := by simpa using hi
    have hiE : i ∉ E := by
      intro h
      exact Finset.disjoint_left.mp hd (by simp) h
    have hxE : Disjoint xs.toFinset E := by
      apply Finset.disjoint_left.mpr
      intro j hj hE
      exact Finset.disjoint_left.mp hd (by simpa using Or.inr hj) hE
    have hxEI : Disjoint xs.toFinset (insert i E) := by
      apply Finset.disjoint_left.mpr
      intro j hj h
      rw [Finset.mem_insert] at h
      rcases h with rfl | h
      · exact hix hj
      · exact Finset.disjoint_left.mp hxE hj h
    simp only [diffEval,List.toFinset_cons]
    rw [ih (insert i E) hn hxEI,ih E hn hxE,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro D _
    simp only [Finset.union_insert,Finset.insert_union,Finset.insert_subset_iff]
    by_cases hR : xs.toFinset ⊆ D
    · by_cases hiD : i ∈ D
      · have hnot : ¬D ⊆ xs.toFinset ∪ E := by
          intro h
          exact (show i ∉ xs.toFinset ∪ E by simp [hix,hiE]) (h hiD)
        simp [hR,hiD,hnot]
      · have heq : D ⊆ insert i (xs.toFinset ∪ E) ↔ D ⊆ xs.toFinset ∪ E := by
          constructor
          · intro h j hj
            rcases Finset.mem_insert.mp (h hj) with rfl | hbase
            · exact (hiD hj).elim
            · exact hbase
          · exact fun h => Finset.Subset.trans h (Finset.subset_insert _ _)
        simp [hR,hiD,heq]
    · simp [hR]

theorem diff_all (f : Finset G → R) (xs : List G)
    (hn : xs.Nodup) (hfull : xs.toFinset = Finset.univ) :
    diffEval (evalSwitch f) xs ∅ = f Finset.univ := by
  rw [diff_exact f xs ∅ hn (by simp)]
  simp [hfull]

end XuGap.ActualGroupSwitch851
#print axioms XuGap.ActualGroupSwitch851.weight_union
#print axioms XuGap.ActualGroupSwitch851.norm_mul
#print axioms XuGap.ActualGroupSwitch851.extraction
#print axioms XuGap.ActualGroupSwitch851.diff_exact
#print axioms XuGap.ActualGroupSwitch851.diff_all
