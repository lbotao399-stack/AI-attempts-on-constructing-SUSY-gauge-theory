import TensorJets.Operators

/-! # Removing components of a current modulo curls -/

noncomputable section
namespace TensorJets
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000

open Filter Topology Function LatticeGap
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag.Symmetry
open scoped ContDiff
variable {n : ℕ} {P Q : Raw} {μ ν : Fin 4}
open LatticeDag TotalJets
variable {i j k l r a b : Fin 4} {ds : List (Fin 4)} {m t : ℕ}
variable {V W : Label}
open LatticeDag.OneMap DerivativeFields
variable {U : Current} {I : Finset (Fin 4)}

section
variable {Y : Current}

/-! Removing a column by lower terms and curls, with a prescribed set of allowed directions. -/

def Supported (I : Finset (Fin 4)) (U : Current) : Prop :=
  ∀ k, k ∉ I → U k = 0

theorem Supported.zero (I : Finset (Fin 4)) : Supported I 0 := fun _ _ => rfl

theorem Supported.add (x : Supported I U) (y : Supported I Y) : Supported I (U+Y) :=
  fun k h => by rw [Pi.add_apply,x k h,y k h,zero_add]

theorem Supported.sub (x : Supported I U) (y : Supported I Y) : Supported I (U-Y) :=
  fun k h => by rw [Pi.sub_apply,x k h,y k h,sub_zero]

theorem Supported.smul (c : ℂ) (x : Supported I U) : Supported I (c • U) :=
  fun k h => by rw [Pi.smul_apply,x k h,smul_zero]

theorem Supported.single (h : i ∈ I) (V : Label) : Supported I (Pi.single i V) := by
  intro k e
  exact Pi.single_eq_of_ne (show k ≠ i from fun a => e (a.symm ▸ h)) _

theorem Supported.drop (h : Supported (insert i I) U) (e : U i = 0) : Supported I U := by
  intro k hk
  rcases eq_or_ne k i with rfl | ne
  · exact e
  exact h k (by simp [ne,hk])

theorem Supported.expand (h : Supported I U) : divD U = ∑ i ∈ I, D i (U i) := by
  rw [divD_apply]
  symm
  exact Finset.sum_subset (Finset.subset_univ I) fun i _ hi => by rw [h i hi,map_zero]

theorem Supported.isolate (h : Supported (insert i I) U) (hi : i ∉ I)
    (g : U ∈ relations n) : D i (U i) ∈ allowed I (n+2) := by
  have z : divD U ∈ Label.dim (n+1) := g.2
  have a : divD U ∈ allowed I (n+2) := old_mem I z
  rw [h.expand,Finset.sum_insert hi] at a
  have b : (∑ k ∈ I, D k (U k)) ∈ allowed I (n+2) :=
    Submodule.sum_mem _ fun k hk => dir_mem hk (mem_vec.mp (show U ∈ vec n from g.1) k)
  have e := sub_mem a b
  rwa [add_sub_cancel_right] at e

end

/-! A supported representative after cancelling a derivative column. -/

theorem allowed_lift (hi : i ∉ I) (h : V ∈ allowed I n) :
    ∃ Y ∈ generated n, Supported (insert i I) Y ∧ Y i = V := by
  induction h using Submodule.span_induction with
  | mem W hw =>
    rcases hw with v | ⟨k,hk,V,hv,rfl⟩
    · by_cases hn : n = 0
      · rw [low_zero v (by omega)]
        exact ⟨0,zero_mem _,Supported.zero _,rfl⟩
      have g : Pi.single i W ∈ generated n :=
        Submodule.subset_span (Or.inl ⟨n-1,by omega,single_mem i v⟩)
      exact ⟨_,g,Supported.single (Finset.mem_insert_self _ _) _,Pi.single_eq_same _ _⟩
    by_cases hn : n < 2
    · rw [low_zero hv (by omega),map_zero]
      exact ⟨0,zero_mem _,Supported.zero _,rfl⟩
    have e : i ≠ k := fun a => hi (a.symm ▸ hk)
    have g : curl i k V ∈ generated n :=
      Submodule.subset_span (Or.inr ⟨n-2,by omega,V,hv,i,k,rfl⟩)
    refine ⟨_,g,(Supported.single (Finset.mem_insert_self _ _) _).sub
      (Supported.single (Finset.mem_insert_of_mem hk) _),?_⟩
    rw [curl,Pi.sub_apply,Pi.single_eq_same,Pi.single_eq_of_ne e,sub_zero]
  | zero => exact ⟨0,zero_mem _,Supported.zero _,rfl⟩
  | add W L _ _ x y =>
    obtain ⟨X,g,a,c⟩ := x
    obtain ⟨Y,j,b,d⟩ := y
    exact ⟨X+Y,add_mem g j,a.add b,by rw [Pi.add_apply,c,d]⟩
  | smul z W _ x =>
    obtain ⟨X,g,a,c⟩ := x
    exact ⟨z • X,Submodule.smul_mem _ _ g,a.smul z,by rw [Pi.smul_apply,c]⟩

theorem remove_column (hi : i ∉ I) (h : U ∈ relations n)
    (s : Supported (insert i I) U) (v : U i ∈ allowed I n) :
    ∃ Y ∈ relations n, Supported I Y ∧ U - Y ∈ generated n := by
  obtain ⟨T,g,a,c⟩ := allowed_lift hi v
  exact ⟨U-T,sub_mem h (generated_le n g),
    (s.sub a).drop (by rw [Pi.sub_apply,c,sub_self]),by rwa [sub_sub_cancel]⟩

section
variable (A : Operators)

/-! Count the distinguished spacetime index on the whole current, including the derivative slot. -/

def Operators.T (j : Fin 4) : Module.End ℂ Current where
  toFun U k := A.X j j (U k) + if k = j then U k else 0
  map_add' U V := by
    funext k
    simp only [Pi.add_apply,map_add]
    split <;> abel
  map_smul' c U := by
    funext k
    simp only [Pi.smul_apply,map_smul,RingHom.id_apply,smul_add]
    split <;> simp

theorem Operators.T_apply (j : Fin 4) (U : Current) (k : Fin 4) :
    A.T j U k = A.X j j (U k) + if k = j then U k else 0 := rfl

theorem Operators.T_self (j : Fin 4) (U : Current) :
    A.T j U j = A.X j j (U j) + U j := by rw [A.T_apply,if_pos rfl]

theorem Operators.T_away (e : k ≠ j) (U : Current) :
    A.T j U k = A.X j j (U k) := by rw [A.T_apply,if_neg e,add_zero]

theorem Operators.T_vec (j : Fin 4) (h : U ∈ vec n) : A.T j U ∈ vec n := by
  refine mem_vec.mpr fun k => ?_
  have v := mem_vec.mp h k
  rw [A.T_apply]
  refine add_mem (A.X_level _ _ _ _ v) ?_
  split
  · exact v
  exact zero_mem _

theorem Operators.T_support (j : Fin 4) (s : Supported I U) : Supported I (A.T j U) := by
  intro k hk
  simp only [A.T_apply,s k hk,map_zero,ite_self,add_zero]

theorem Operators.T_div (j : Fin 4) (U : Current) :
    divD (A.T j U) = A.X j j (divD U) := by
  rw [divD_apply,divD_apply,map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [A.X_D,A.T_apply,map_add]
  split
  · subst k
    rfl
  rw [map_zero]

theorem Operators.T_rel (j : Fin 4) (h : U ∈ relations n) : A.T j U ∈ relations n := by
  refine ⟨A.T_vec j h.1,?_⟩
  change divD _ ∈ Label.dim (n+1)
  rw [A.T_div]
  exact A.X_level _ _ _ _ h.2

/-! The four counts commute and preserve the subspace generated by lower terms and curls. -/

theorem Operators.T_comm (i j : Fin 4) (U : Current) :
    A.T i (A.T j U) = A.T j (A.T i U) := by
  funext k
  simp only [A.T_apply,map_add]
  rw [A.N_N i j]
  split_ifs <;> (try simp only [map_zero]) <;> abel

theorem Operators.T_single (j k : Fin 4) (V : Label) :
    A.T j (Pi.single k V) = Pi.single k (A.X j j V + if k = j then V else 0) := by
  funext i
  rw [A.T_apply]
  by_cases e : i = k
  · subst i
    rw [Pi.single_eq_same,Pi.single_eq_same]
  rw [Pi.single_eq_of_ne e,Pi.single_eq_of_ne e,map_zero,ite_self,add_zero]

theorem Operators.T_curl (j k l : Fin 4) (V : Label) :
    A.T j (curl k l V) = curl k l
      (A.X j j V + (if k = j then V else 0) + (if l = j then V else 0)) := by
  rw [curl,curl,map_sub,A.T_single,A.T_single,A.X_D,A.X_D]
  by_cases hk : k = j
  · subst k
    by_cases hl : l = j
    · subst l
      simp
    simp only [if_pos rfl,if_neg hl,if_true,map_add,add_zero]
  by_cases hl : l = j
  · subst l
    simp only [if_pos rfl,if_neg hk,if_true,map_add,add_zero]
  simp only [if_neg hk,if_neg hl,add_zero]

theorem Operators.T_gen (j : Fin 4) (h : U ∈ generated n) : A.T j U ∈ generated n := by
  induction h using Submodule.span_induction with
  | mem W hw =>
    apply Submodule.subset_span
    rcases hw with ⟨m,hm,hW⟩ | ⟨m,hm,V,v,k,l,rfl⟩
    · exact Or.inl ⟨m,hm,A.T_vec j hW⟩
    rw [A.T_curl]
    refine Or.inr ⟨m,hm,_,?_,k,l,rfl⟩
    have a := A.X_level j j _ _ v
    refine add_mem (add_mem a ?_) ?_ <;> split <;> first | exact v | exact zero_mem _
  | zero => rw [map_zero]; exact zero_mem _
  | add _ _ _ _ x y => rw [map_add]; exact add_mem x y
  | smul c _ _ x => rw [map_smul]; exact Submodule.smul_mem _ c x

end

#print axioms TensorJets.Supported
#print axioms TensorJets.Supported.zero
#print axioms TensorJets.Supported.add
#print axioms TensorJets.Supported.sub
#print axioms TensorJets.Supported.smul
#print axioms TensorJets.Supported.single
#print axioms TensorJets.Supported.drop
#print axioms TensorJets.Supported.expand
#print axioms TensorJets.Supported.isolate
#print axioms TensorJets.allowed_lift
#print axioms TensorJets.remove_column
#print axioms TensorJets.Operators.T
#print axioms TensorJets.Operators.T_apply
#print axioms TensorJets.Operators.T_self
#print axioms TensorJets.Operators.T_away
#print axioms TensorJets.Operators.T_vec
#print axioms TensorJets.Operators.T_support
#print axioms TensorJets.Operators.T_div
#print axioms TensorJets.Operators.T_rel
#print axioms TensorJets.Operators.T_comm
#print axioms TensorJets.Operators.T_single
#print axioms TensorJets.Operators.T_curl
#print axioms TensorJets.Operators.T_gen

end TensorJets
end
