import ActualPortCenteredContactExpand432
/-! Exact ordered concatenation of the actual whole split expansion.
One shared auxiliary copy: cross inversion sign from the first aux
letters passing the second retained letters is explicit. -/
namespace Paper
noncomputable section
set_option maxHeartbeats 700000
variable {n:Type*}

def actualPortCenteredSplitJoin432(t s:ActualPortCenteredSplitTerm432 n):ActualPortCenteredSplitTerm432 n:=
  ⟨t.c*s.c*(-1:ℂ)^(t.r.length*s.l.length),t.l++s.l,t.r++s.r⟩

theorem actualPortCenteredSplitJoinHeadL432(a:ℂ)(i:n)(t s:ActualPortCenteredSplitTerm432 n):
    actualPortCenteredSplitJoin432 (actualPortCenteredSplitL432 a i t) s=
      actualPortCenteredSplitL432 a i (actualPortCenteredSplitJoin432 t s):=by
  cases t
  cases s
  simp [actualPortCenteredSplitJoin432,actualPortCenteredSplitL432] <;> ring

theorem actualPortCenteredSplitJoinHeadR432(b:ℂ)(i:n)(t s:ActualPortCenteredSplitTerm432 n):
    actualPortCenteredSplitJoin432 (actualPortCenteredSplitR432 b i t) s=
      actualPortCenteredSplitR432 b i (actualPortCenteredSplitJoin432 t s):=by
  cases t
  cases s
  simp [actualPortCenteredSplitJoin432,actualPortCenteredSplitR432,List.length_append,Nat.add_mul,pow_add] <;> ring

theorem actualPortCenteredSplitAppendRoster432(a b:ℂ)(l r:List n):
    actualPortCenteredSplitExpand432 a b (l++r)=
      (actualPortCenteredSplitExpand432 a b l).flatMap fun t=>
        (actualPortCenteredSplitExpand432 a b r).map (actualPortCenteredSplitJoin432 t):=by
  induction l with
  | nil=>
    simp only [List.nil_append,actualPortCenteredSplitExpand432,List.flatMap_cons,List.flatMap_nil,List.append_nil]
    conv_lhs => rw [←List.map_id (actualPortCenteredSplitExpand432 a b r)]
    apply List.map_congr_left
    intro t ht
    cases t
    simp [actualPortCenteredSplitJoin432]
  | cons i l ih=>
    simp only [List.cons_append,actualPortCenteredSplitExpand432,ih,List.flatMap_append,
      List.map_flatMap,List.flatMap_map,Function.comp_def,List.map_map,
      ←actualPortCenteredSplitJoinHeadL432,←actualPortCenteredSplitJoinHeadR432]

end
end Paper
#print axioms Paper.actualPortCenteredSplitAppendRoster432
