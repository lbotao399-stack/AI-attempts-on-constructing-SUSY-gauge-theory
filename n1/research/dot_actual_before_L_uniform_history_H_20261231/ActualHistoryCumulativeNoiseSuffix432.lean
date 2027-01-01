import ActualHistoryCumulativeNoiseRoster432

/-! Literal chronology of each injected ordinary noise:
its propagated filter is the exact subsequent suffix of the
same history. The hard2 base never appears in noise list. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo

def actualHistNoiseSuffixRecipe432 : List ActualOrdinaryHistoryStep→
    List (List ActualOrdinaryHistoryStep×ℝ)
  | []=>[]
  | s::ss=>(ss,s.κ)::actualHistNoiseSuffixRecipe432 ss

theorem actualHistCumulativeAppendLast432 (ss:List ActualOrdinaryHistoryStep)
    (s:ActualOrdinaryHistoryStep):
    actualHistCumulative432 (ss++[s])=
      actualHistAppendCumulative432 (actualHistCumulative432 ss) s:=by
  simp [actualHistCumulative432,List.foldl_append]

theorem actualHistNoiseSuffixRecipeAppend432 (ss:List ActualOrdinaryHistoryStep)
    (s:ActualOrdinaryHistoryStep):
    actualHistNoiseSuffixRecipe432 (ss++[s])=
      (actualHistNoiseSuffixRecipe432 ss).map (fun n=>(n.1++[s],n.2))++[([],s.κ)]:=by
  induction ss with
  | nil=>rfl
  | cons t ts ih=>simp [actualHistNoiseSuffixRecipe432,ih]

theorem actualHistNoiseSuffixMapAppend432 (ss:List ActualOrdinaryHistoryStep)
    (s:ActualOrdinaryHistoryStep):
    (actualHistNoiseSuffixRecipe432 (ss++[s])).map
      (fun n=>(actualHistCumulative432 n.1,n.2))=
      actualHistNoisePropagate432 s ((actualHistNoiseSuffixRecipe432 ss).map
        (fun n=>(actualHistCumulative432 n.1,n.2)))++[(actualHistEmptyCumulative432,s.κ)]:=by
  rw [actualHistNoiseSuffixRecipeAppend432,List.map_append]
  simp [actualHistNoisePropagate432,List.map_map,Function.comp_def,
    actualHistCumulativeAppendLast432,actualHistCumulative432]

theorem actualHistCovNoiseSuffix432 (steps:List ActualOrdinaryHistoryStep):
    (steps.foldl actualHistCovStateAppend432 actualHistCovStateEmpty432).noise=
      (actualHistNoiseSuffixRecipe432 steps).map
        (fun n=>(actualHistCumulative432 n.1,n.2)):=by
  induction steps using List.reverseRecOn with
  | nil=>rfl
  | append_singleton ss s ih=>
    rw [List.foldl_append]
    simp only [List.foldl_cons,List.foldl_nil,actualHistCovStateAppend432]
    rw [ih,actualHistNoiseSuffixMapAppend432]

/-- Every actual noise endpoint is a literal suffix with its
own stored κ (not a fake independent covariance datum). -/
theorem actualHistNoiseSuffixWitness432 (steps:List ActualOrdinaryHistoryStep)
    (n:ActualHistNoiseEndpoint432)
    (hn:n∈(steps.foldl actualHistCovStateAppend432 actualHistCovStateEmpty432).noise):
    ∃pre s tail,steps=pre++s::tail ∧ n=(actualHistCumulative432 tail,s.κ):=by
  have hR:∀ss:List ActualOrdinaryHistoryStep,∀m∈actualHistNoiseSuffixRecipe432 ss,
      ∃pre s tail,ss=pre++s::tail ∧ m=(tail,s.κ):=by
    intro ss
    induction ss with
    | nil=>simp [actualHistNoiseSuffixRecipe432]
    | cons s ss ih=>
      intro m hm
      rcases List.mem_cons.mp hm with rfl|hm
      · exact ⟨[],s,ss,rfl,rfl⟩
      · obtain ⟨pre,t,tail,hss,he⟩:=ih m hm
        exact ⟨s::pre,t,tail,by simp [hss],he⟩
  rw [actualHistCovNoiseSuffix432] at hn
  obtain ⟨m,hm,rfl⟩:=List.mem_map.mp hn
  obtain ⟨pre,s,tail,he,hm'⟩:=hR steps m hm
  exact ⟨pre,s,tail,he,by rw [hm']⟩

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualHistCovNoiseSuffix432
#print axioms Step17Source.Occupied.HardTwo.actualHistNoiseSuffixWitness432
