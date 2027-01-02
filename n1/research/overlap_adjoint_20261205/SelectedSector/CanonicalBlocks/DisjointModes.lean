import CanonicalBlocks.Reduction

/-! Disjoint mode lists do not change any sign or introduce any extra scalar contacts. The order of the list product also fixes the order of repeated branches. -/
namespace XuGap.CanonicalBlocks
noncomputable section
open scoped BigOperators
open PhysicalKeys

variable {F : Type}

theorem combine_assoc (z : ℂ) (u v w : series F) :
    combine z u (combine 1 v w) = combine 1 (combine z u v) w := by
  simp only [combine,List.flatMap_assoc,List.flatMap_map,List.map_flatMap,List.map_map]
  apply congrArg (fun f => w.flatMap f)
  funext t
  apply congrArg (fun f => v.flatMap f)
  funext r
  apply congrArg (fun f => u.map f)
  funext s
  simp only [Function.comp_apply,join,one_mul,List.append_assoc]
  congr 1
  ring

theorem unit_combine (w : series F) :
    combine 1 [(1,[])] w = w := by
  induction w with
  | nil => rfl
  | cons t w ih =>
    change join 1 (1,[]) t :: combine 1 [(1,[])] w = _
    simp [ih,join]

def apart (u v : List (F × Bool)) := ∀ t ∈ u, ∀ y ∈ v, t.1 ≠ y.1

variable [DecidableEq F]

theorem dedup_append {m n : List F} (d : m.Disjoint n) :
    (m++n).dedup = m.dedup ++ n.dedup := by
  induction m with
  | nil => rfl
  | cons i m ih =>
    obtain ⟨ne,l⟩ := List.disjoint_cons_left.mp d
    rw [List.cons_append]
    by_cases h : i ∈ m
    · rw [List.dedup_cons_of_mem (List.mem_append_left n h),List.dedup_cons_of_mem h,ih l]
    · rw [List.dedup_cons_of_notMem (by simp [h,ne]),List.dedup_cons_of_notMem h,ih l,
        List.cons_append]

variable (i : F) (u v : List (F × Bool)) (no : ∀ y ∈ v, i ≠ y.1)

include no in
theorem disjoint_extract :
    here i (u++v) = here i u ∧ away i (u++v) = away i u ++ v ∧ sign i (u++v) = sign i u := by
  have e : here i v = [] := List.filter_eq_nil_iff.mpr
    fun y hy eq => no y hy (of_decide_eq_true eq).symm
  have a : away i v = v := List.filter_eq_self.mpr
    fun y hy => by simp [(no y hy).symm]
  have f (p : List (F × Bool)) : here i (p++v) = here i p := by
    rw [here,List.filter_append,show v.filter _ = [] from e,List.append_nil]
    rfl
  refine ⟨f u,by rw [away,List.filter_append,show v.filter _ = v from a]; rfl,?_⟩
  have one : sign i v = 1 := by
    clear a f
    induction v with
    | nil => rfl
    | cons t v ih =>
      have ne := (no t List.mem_cons_self).symm
      have hv : here i v = [] := by simpa [here,ne] using e
      rw [sign,if_neg ne,ih (fun y hy => no y (List.mem_cons_of_mem t hy)) hv,hv,
        List.length_nil,pow_zero,mul_one]
  induction u with
  | nil => exact one
  | cons t u ih =>
    simp only [List.cons_append,sign,ih,f]

end
end XuGap.CanonicalBlocks
#print axioms XuGap.CanonicalBlocks.combine_assoc
#print axioms XuGap.CanonicalBlocks.unit_combine
#print axioms XuGap.CanonicalBlocks.apart
#print axioms XuGap.CanonicalBlocks.dedup_append
#print axioms XuGap.CanonicalBlocks.disjoint_extract
