import CanonicalBlocks.Split

/-! Retain one branch for every original component, including the scalar branches. Recover the exact signed coefficient by multiplying these entries. -/
namespace XuGap.CanonicalBlocks
noncomputable section
open scoped BigOperators
open PhysicalKeys

variable {F : Type} [DecidableEq F] (blocks : List (List (F × Bool)))
    (disj : blocks.Pairwise apart)

omit [DecidableEq F] in
theorem apart_flat (u : List (F × Bool)) (d : ∀ v ∈ blocks, apart u v) :
    apart u blocks.flatten := by
  intro a ha b hb
  obtain ⟨v,hv,h⟩ := List.mem_flatten.mp hb
  exact d v hv a ha b h

include disj in
theorem block_mass (r : ℝ) :
    mass r (reduce blocks.flatten) = (blocks.map (fun u => mass r (reduce u))).prod := by
  induction blocks with
  | nil => simp [reduce,reduceModes,mass,price]
  | cons u b ih =>
    obtain ⟨h,e⟩ := List.pairwise_cons.mp disj
    rw [List.flatten_cons,mass_append _ _ (apart_flat b u h),ih e,List.map_cons,List.prod_cons]

def components (blocks : List (List (F × Bool))) (t : ℂ × List (F × Bool)) (parts : series F) :=
  List.Forall₂ (fun u v => v ∈ reduce u) blocks parts ∧
    t.1 = (parts.map Prod.fst).prod ∧ t.2 = parts.flatMap Prod.snd

include disj in
theorem block_parts {t : ℂ × List (F × Bool)} (h : t ∈ reduce blocks.flatten) :
    ∃ parts : series F, components blocks t parts := by
  induction blocks generalizing t with
  | nil =>
    have ht : t = (1,[]) := List.mem_singleton.mp h
    exact ⟨[],.nil,congrArg Prod.fst ht,congrArg Prod.snd ht⟩
  | cons u b ih =>
    obtain ⟨d,e⟩ := List.pairwise_cons.mp disj
    rw [List.flatten_cons,split_reduce _ _ (apart_flat b u d)] at h
    obtain ⟨v,hv,a,ha,rfl⟩ := combine_mem 1 h
    obtain ⟨ps,rel,scalar,word⟩ := ih e hv
    refine ⟨a::ps,.cons ha rel,?_,?_⟩
    · simp only [join,one_mul,scalar,List.map_cons,List.prod_cons,mul_comm]
    · rw [join,List.flatMap_cons,word]

end
end XuGap.CanonicalBlocks
#print axioms XuGap.CanonicalBlocks.apart_flat
#print axioms XuGap.CanonicalBlocks.block_mass
#print axioms XuGap.CanonicalBlocks.components
#print axioms XuGap.CanonicalBlocks.block_parts
