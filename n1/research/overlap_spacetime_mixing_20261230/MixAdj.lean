import MixLocal
import GoT.Lib.Labels

/-!
# Formal adjoints stay in the compact algebra
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
namespace SpacetimeMixing
variable {T : Theory} {ι : Type} {F : Filter ι} {X : ι → E4}

theorem compact_star (f : Test) (a : HasCompactSupport f) : HasCompactSupport (cj f) := by
  refine a.isCompact.of_isClosed_subset (isClosed_tsupport _) (closure_mono ?_)
  intro x h m
  apply h
  rw [cj_apply,m,map_zero]

theorem word_adj (s : SYM T) (l : List (T.L × Test)) (c : CompactWord (T := T) l) :
    ∃ m : List (T.L × Test), CompactWord (T := T) m ∧ IsAdj (word T l) (word T m) := by
  induction l with
  | nil => exact ⟨[],by intro a ha; simp at ha,fun _ _ => rfl⟩
  | cons a l ih =>
    obtain ⟨m,k,z⟩ := ih (fun p hp => c p (List.mem_cons_of_mem _ hp))
    refine ⟨m ++ [(T.star a.1,cj a.2)],?_,?_⟩
    · intro p hp
      rcases List.mem_append.mp hp with h|h
      · exact k p h
      · obtain rfl := List.mem_singleton.mp h
        exact compact_star _ (c a (List.mem_cons_self ..))
    · simpa only [word,List.map_cons,List.prod_cons,List.map_append,List.prod_append,
        List.map_nil,List.prod_nil,mul_one] using (adj_field s a.1 a.2).mul z

theorem polynomial_adj (s : SYM T) {A : Module.End ℂ T.U.smooth} (p : A ∈ localPoly T) :
    ∃ B ∈ localPoly T, IsAdj A B := by
  unfold localPoly at p
  induction p using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨l,c,rfl⟩ := ha
    obtain ⟨m,k,z⟩ := word_adj s l c
    exact ⟨word T m,Submodule.subset_span ⟨m,k,rfl⟩,z⟩
  | zero => exact ⟨0,(localPoly T).zero_mem,by intro v w; simp⟩
  | add a b _ _ i j =>
    obtain ⟨B,h,g⟩ := i
    obtain ⟨D,l,t⟩ := j
    refine ⟨B+D,(localPoly T).add_mem h l,fun v w => ?_⟩
    simp only [LinearMap.add_apply,Submodule.coe_add,inner_add_left,inner_add_right,g v w,t v w]
  | smul c a _ i =>
    obtain ⟨B,h,g⟩ := i
    exact ⟨_,(localPoly T).smul_mem _ h,g.smul c⟩

#print axioms SpacetimeMixing.compact_star
#print axioms SpacetimeMixing.word_adj
#print axioms SpacetimeMixing.polynomial_adj
end SpacetimeMixing
