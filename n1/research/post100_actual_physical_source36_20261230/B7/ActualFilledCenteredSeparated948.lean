import XuGap.ActualFilledCenteredCharge948

/-! Actual native finite normal-order recursion has stable fuel. Its appending
property under zero cross contacts is the exact separated-word carrier rule. -/
noncomputable section
open scoped BigOperators
open XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.ActualFilledCenteredSeparated948
open XuGap.ActualFilledCenteredNative948
variable {n : ℕ} [NeZero n]

theorem aux_stable (J : NativeRow n → NativeRow n → ℂ)
    (a b : ℕ) (fs : List (NativeRow n))
    (ha : fs.length < a) (hb : fs.length < b) :
    centeredAux J a fs = centeredAux J b fs := by
  induction a generalizing b fs with
  | zero => omega
  | succ a ih =>
    cases b with
    | zero => omega
    | succ b =>
      cases fs with
      | nil => rfl
      | cons f fs =>
        simp only [centeredAux]
        have h1 : fs.length < a := by simp at ha; omega
        have h2 : fs.length < b := by simp at hb; omega
        rw [ih b fs h1 h2]
        congr 1
        apply Finset.sum_congr rfl
        intro j _
        rw [ih b (fs.eraseIdx j.val)
          (lt_of_le_of_lt (List.length_eraseIdx_le fs j.val) h1)
          (lt_of_le_of_lt (List.length_eraseIdx_le fs j.val) h2)]

/-- Stable ordinary recursion on the actual list, independent of fuel. -/
theorem centered_cons (f : NativeRow n) (fs : List (NativeRow n)) :
    centered (f::fs) = row f * centered fs +
      ∑ j : Fin fs.length, ((-1:ℂ)^j.val * fineContact f (fs.get j)) •
        centered (fs.eraseIdx j.val) := by
  simp only [centered, List.length_cons, centeredAux]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [aux_stable fineContact (fs.length+1) ((fs.eraseIdx j.val).length+1) (fs.eraseIdx j.val)
      (lt_of_le_of_lt (List.length_eraseIdx_le fs j.val) (Nat.lt_succ_self _))
      (Nat.lt_succ_self _)]

/-- Across actual rows whose cross fine contacts vanish, the centered
ordinary word of the concatenated list factors in the original order. -/
theorem centered_append_zero (fs gs : List (NativeRow n))
    (h : ∀ f ∈ fs, ∀ g ∈ gs, fineContact f g = 0) :
    centered (fs ++ gs) = centered fs * centered gs := by
  cases fs with
  | nil => simp [centered_empty]
  | cons f fs =>
    have ht : ∀ u ∈ fs, ∀ v ∈ gs, fineContact u v = 0 := by
      intro u hu v hv
      exact h u (List.mem_cons_of_mem _ hu) v hv
    rw [List.cons_append, centered_cons, centered_cons,
      centered_append_zero fs gs ht, add_mul, mul_assoc]
    congr 1
    rw [Finset.sum_mul]
    let F (j : Fin (fs ++ gs).length) : Obs n :=
      ((-1:ℂ)^j.val * fineContact f ((fs++gs).get j)) •
        centered ((fs++gs).eraseIdx j.val)
    let e : Fin (fs.length + gs.length) ≃ Fin (fs++gs).length :=
      finCongr (show (fs++gs).length = fs.length+gs.length by simp).symm
    change (∑ j, F j) = _
    rw [← Equiv.sum_comp e F, Fin.sum_univ_add]
    have hr : (∑ j : Fin gs.length, F (e (Fin.natAdd fs.length j))) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      have hg : (fs++gs).get (e (Fin.natAdd fs.length j)) = gs.get j := by
        simp only [List.get_eq_getElem]
        change (fs++gs)[fs.length+j.val] = gs[j.val]
        rw [List.getElem_append_right (by omega)]
        simp
      unfold F
      rw [hg,h f List.mem_cons_self (gs.get j) (List.get_mem gs j)]
      simp
    rw [hr, add_zero]
    apply Finset.sum_congr rfl
    intro j _
    have he : ∀ u ∈ fs.eraseIdx j.val, ∀ v ∈ gs, fineContact u v = 0 := by
      intro u hu v hv
      exact ht u (List.mem_of_mem_eraseIdx hu) v hv
    change ((-1:ℂ)^j.val * fineContact f ((fs++gs).get (e (Fin.castAdd gs.length j)))) •
      centered ((fs++gs).eraseIdx j.val) = _
    have hg : (fs++gs).get (e (Fin.castAdd gs.length j)) = fs.get j := by
      simp only [List.get_eq_getElem]
      change (fs++gs)[j.val] = fs[j.val]
      exact List.getElem_append_left j.isLt
    rw [hg, List.eraseIdx_append_of_lt_length j.isLt gs,
      centered_append_zero (fs.eraseIdx j.val) gs he, Algebra.smul_mul_assoc]
termination_by fs.length
decreasing_by
  all_goals simp_wf
  all_goals simp_all
  all_goals exact lt_of_le_of_lt (List.length_eraseIdx_le fs j.val) (Nat.lt_succ_self _)

/-- Actual microscopic disjoint-site support of each pair of rows implies
zero fine contact and the exact original-order group product. -/
def siteSeparated (fs gs : List (NativeRow n)) : Prop :=
  ∀ f ∈ fs, ∀ g ∈ gs, ∀ i j : Slot n, i.1 = j.1 → f i = 0 ∨ g j = 0

theorem centered_append_siteSeparated (fs gs : List (NativeRow n))
    (h : siteSeparated fs gs) : centered (fs++gs) = centered fs * centered gs :=
  centered_append_zero fs gs (fun f hf g hg => fineContact_zero_of_site_disjoint f g (h f hf g hg))

/-- Any finite number of actually separated groups, with their original
word order, can be evaluated groupwise before the final ordinary read.
There is no independence assumption on the interacting gauge measure. -/
theorem centered_flatten_siteSeparated (ws : List (List (NativeRow n)))
    (h : ws.Pairwise siteSeparated) :
    centered ws.flatten = (ws.map centered).prod := by
  induction ws with
  | nil => simp [centered_empty]
  | cons fs gs ih =>
    obtain ⟨ha,hb⟩ := List.pairwise_cons.mp h
    have hc : siteSeparated fs gs.flatten := by
      intro f hf g hg
      obtain ⟨s,hs,hg'⟩ := List.mem_flatten.mp hg
      exact ha s hs f hf g hg'
    simpa only [List.flatten_cons,List.map_cons,List.prod_cons] using
      (centered_append_siteSeparated fs gs.flatten hc).trans
        (congrArg (centered fs * ·) (ih hb))

#print axioms aux_stable
#print axioms centered_cons
#print axioms centered_append_zero
#print axioms centered_append_siteSeparated
#print axioms centered_flatten_siteSeparated
end XuGap.ActualFilledCenteredSeparated948
end
