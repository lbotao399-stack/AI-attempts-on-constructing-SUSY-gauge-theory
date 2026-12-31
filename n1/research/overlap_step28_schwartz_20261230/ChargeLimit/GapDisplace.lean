import ChargeLimit.GapPositions

/-! Varying one gap translates exactly the suffix, without
moving any insertion in the other three coordinates. -/
noncomputable section
open Paper Filter Set
open scoped Topology
namespace ChargeLimit.Heat.Gaps
variable {n k : ℕ} {χ : Fin 3} {X Y : Tuple4 n} {u : Points n} {j : Slot n}

lemma walk_update (u : Points n) (j : Slot n) (r : ℝ) (k : ℕ) :
    walk (Function.update u j r) k = walk u k + (if j.val < k then r-u j else 0) := by
  induction k with
  | zero => simp [walk]
  | succ k ih =>
    unfold walk at ih ⊢
    rw [Finset.sum_range_succ,Finset.sum_range_succ,ih]
    by_cases h : k = j.val
    · subst k
      simp [j.isLt]
    have he : (if hs : k < n-1 then Function.update u j r ⟨k,hs⟩ else 0) =
        (if hs : k < n-1 then u ⟨k,hs⟩ else 0) := by
      split
      · exact Function.update_of_ne (fun e => h (congrArg Fin.val e)) _ _
      · rfl
    simp only [he,show j.val < k+1 ↔ j.val < k by omega]
    exact add_right_comm _ _ _

def shift (χ : Fin 3) (r : ℝ) (z : Space) : Space :=
  WithLp.toLp 2 fun μ => if μ = χ.castSucc then z μ + r else z μ

def suffix (χ : Fin 3) (j : Slot n) (r : ℝ) (X : Tuple4 n) (i : Fin n) :=
  if j.val < i.val then shift χ r (X i) else X i

lemma place_update (χ : Fin 3) (X : Tuple4 n) (u : Points n) (j : Slot n) (r : ℝ) :
    place χ X (Function.update u j r) = suffix χ j (r-u j) (place χ X u) := by
  ext i μ
  by_cases hi : j.val < i.val <;> by_cases hm : μ = χ.castSucc <;>
    simp [place,suffix,shift,walk_update,hi,hm,add_assoc]

theorem place_line (χ : Fin 3) (X : Tuple4 n) (u : Points n) (j : Slot n) (r : ℝ) :
    place χ X (Function.update u j r) =
      suffix χ j r (place χ X (Function.update u j 0)) := by
  have h := place_update χ X (Function.update u j 0) j r
  simpa only [Function.update_idem,Function.update_self,sub_zero] using h

end ChargeLimit.Heat.Gaps
