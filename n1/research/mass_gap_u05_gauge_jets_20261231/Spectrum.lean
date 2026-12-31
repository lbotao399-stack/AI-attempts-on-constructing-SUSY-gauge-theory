import TensorJets.Currents
import TensorJets.Diagonal

/-! # The spectral bound in four spacetime directions -/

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
variable (A : Operators)

section
variable {d : ℕ}

/-! Every application eliminates one more column after the distinguished direction is empty. -/

theorem Operators.T_generate (j : Fin 4) (d : ℕ) (h : U ∈ generated n) :
    (A.T j)^[d] U ∈ generated n := by
  induction d generalizing U with
  | zero => exact h
  | succ d ih =>
    rw [Function.iterate_succ_apply]
    exact ih (A.T_gen j h)

theorem Operators.T_sub (j : Fin 4) (d : ℕ) (U Y : Current) :
    (A.T j)^[d] (U - Y) = (A.T j)^[d] U - (A.T j)^[d] Y := by
  induction d generalizing U Y with
  | zero => rfl
  | succ d ih =>
    simp only [Function.iterate_succ_apply,map_sub,ih]

theorem Operators.transfer (j : Fin 4) (d : ℕ) {Y : Current}
    (h : U-Y ∈ generated n) (e : (A.T j)^[d] Y ∈ generated n) :
    (A.T j)^[d] U ∈ generated n := by
  have m := add_mem (A.T_generate j d h) e
  rwa [A.T_sub,sub_add_cancel] at m

theorem Operators.prune (h : U ∈ relations n) (s : Supported I U) (hj : j ∉ I) :
    (A.T j)^[I.card] U ∈ generated n := by
  induction I using Finset.induction_on generalizing U with
  | empty =>
    have e : U = 0 := funext fun k => s k (by simp)
    rw [Finset.card_empty, Function.iterate_zero_apply,e]
    exact zero_mem _
  | @insert i I hi ih =>
    have hji : i ≠ j := fun a => hj (a ▸ Finset.mem_insert_self i I)
    have h' : j ∉ I := fun a => hj (Finset.mem_insert_of_mem a)
    have v := mem_vec.mp (show U ∈ vec n from h.1) i
    have e : A.T j U i ∈ allowed I n := by
      rw [A.T_away hji]
      exact A.shear hi h' v (s.isolate hi h)
    obtain ⟨Y,r,t,g⟩ := remove_column hi (A.T_rel j h) (A.T_support j s) e
    rw [Finset.card_insert_of_not_mem hi,Function.iterate_succ_apply]
    exact A.transfer _ _ g (ih r t h')

end

/-! A degree-four annihilator of each index count on the leading relations. -/

theorem Operators.annihilate (h : U ∈ relations n) (j : Fin 4) :
    (A.T j)^[3] (A.T j U - U) ∈ generated n := by
  let I := Finset.univ.erase j
  have hj : j ∉ I := Finset.not_mem_erase _ _
  have e : insert j I = Finset.univ := Finset.insert_erase (Finset.mem_univ j)
  have s (W : Current) : Supported (insert j I) W := by
    rw [e]
    exact fun k u => (u (Finset.mem_univ k)).elim
  have p : (A.T j U - U) j ∈ allowed I n := by
    rw [Pi.sub_apply,A.T_self,add_sub_cancel_right]
    exact A.diagonal hj (mem_vec.mp (show U ∈ vec n from h.1) j) ((s U).isolate hj h)
  obtain ⟨Y,r,t,g⟩ := remove_column hj (sub_mem (A.T_rel j h) h) (s _) p
  have k := A.prune r t hj
  have m : I.card = 3 := by
    rw [show I = Finset.univ.erase j from rfl,Finset.card_erase_of_mem (Finset.mem_univ _)]
    rfl
  rw [m] at k
  exact A.transfer _ _ g k

/-- An eigenvalue equation only modulo generated terms. -/
def Operators.eigen (n : ℕ) (U : Current) (i : Fin 4) (c : ℕ) : Prop :=
  A.T i U - (c:ℂ) • U ∈ generated n

theorem Operators.stable (g : A.eigen n U i m) (j : Fin 4) :
    A.eigen n (A.T j U) i m := by
  have h := A.T_gen j g
  rw [map_sub,map_smul,A.T_comm j i] at h
  exact h

theorem Operators.find_bit {P : Current → Prop} (hu : P U)
    (ht : ∀ U, P U → P (A.T i U)) (x : U ∉ generated n)
    (g : (A.T i)^[m] (A.T i U - U) ∈ generated n) :
    ∃ Y, P Y ∧ Y ∉ generated n ∧ ∃ c ≤ 1, A.eigen n Y i c := by
  induction m generalizing U with
  | zero =>
    refine ⟨U,hu,x,1,le_rfl,?_⟩
    simpa only [Operators.eigen, Nat.cast_one,one_smul,Function.iterate_zero_apply] using g
  | succ m ih =>
    by_cases a : A.T i U ∈ generated n
    · refine ⟨U,hu,x,0,Nat.zero_le _,?_⟩
      simpa only [Operators.eigen,Nat.cast_zero,zero_smul,sub_zero] using a
    rw [Function.iterate_succ_apply,map_sub] at g
    exact ih (ht U hu) a g

/-! Extract a simultaneous system of four bits in any hypothetical nonzero obstruction space. -/

theorem Operators.find_on (h : U ∈ relations n) (x : U ∉ generated n)
    (I : Finset (Fin 4)) :
    ∃ Y ∈ relations n, Y ∉ generated n ∧ ∀ j ∈ I, ∃ c ≤ 1, A.eigen n Y j c := by
  induction I using Finset.induction_on with
  | empty => exact ⟨U,h,x,by simp⟩
  | @insert i I _ ih =>
    obtain ⟨Y,r,d,g⟩ := ih
    let holds (W : Current) :=
      W ∈ relations n ∧ ∀ j ∈ I, ∃ c ≤ 1, A.eigen n W j c
    have stable : ∀ W, holds W → holds (A.T i W) := by
      rintro W ⟨a,b⟩
      refine ⟨A.T_rel i a,fun j hj => ?_⟩
      obtain ⟨c,hc,e⟩ := b j hj
      exact ⟨c,hc,A.stable e i⟩
    obtain ⟨W,⟨p,q⟩,u,v⟩ := A.find_bit (P := holds) ⟨r,g⟩ stable d (A.annihilate r i)
    refine ⟨W,p,u,fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl|m
    · exact v
    exact q j m

theorem Operators.bits (h : U ∈ relations n) (x : U ∉ generated n) :
    ∃ Y ∈ relations n, Y ∉ generated n ∧
      ∃ b : Fin 4 → ℕ, (∀ j, A.eigen n Y j (b j)) ∧ (∑ j, b j) ≤ 4 := by
  obtain ⟨Y,r,a,g⟩ := A.find_on h x Finset.univ
  choose b hb he using fun j => g j (Finset.mem_univ _)
  refine ⟨Y,r,a,b,he,?_⟩
  calc
    _ ≤ ∑ _ : Fin 4, 1 := Finset.sum_le_sum fun j _ => hb j
    _ = 4 := by simp

theorem Operators.sum_eigen {b : Fin 4 → ℕ} (e : ∀ j, A.eigen n U j (b j)) :
    (∑ j, A.T j U) - ((∑ j, b j : ℕ):ℂ) • U ∈ generated n := by
  rw [Nat.cast_sum,Finset.sum_smul,← Finset.sum_sub_distrib]
  exact Submodule.sum_mem _ fun j _ => e j

/-! The total spacetime degree of a surviving current is at most four. -/

theorem Operators.total (U : Current) (k : Fin 4) :
    (∑ j, A.T j U) k = (∑ j, A.X j j (U k)) + U k := by
  simp only [Finset.sum_apply,A.T_apply,Finset.sum_add_distrib]
  simp

theorem Operators.leading (h : U ∈ relations n) (hn : 0 < n) :
    (∑ j, A.T j U) + (3/2:ℂ) • each charge U -
      ((n:ℂ)/2+1) • U ∈ generated n := by
  apply Submodule.subset_span
  refine Or.inl ⟨n-1,by omega,mem_vec.mpr fun k => ?_⟩
  have v := mem_vec.mp (show U ∈ vec n from h.1) k
  rw [Pi.sub_apply,Pi.add_apply,A.total,Pi.smul_apply,each_apply,
    Pi.smul_apply,add_smul,one_smul]
  convert A.weight n _ v using 1
  abel

theorem Operators.balance (h : U ∈ relations n) (hn : 0 < n) :
    (∑ j, A.T j U) - ((n:ℂ)/2+1) • U ∈ generated n := by
  have m := sub_mem (A.leading h hn)
    (Submodule.smul_mem _ (3/2:ℂ) (charge_boundary h))
  convert m using 1
  abel

theorem Operators.high (A : Operators) (hn : 6 < n) (h : U ∈ relations n) : U ∈ generated n := by
  by_contra x
  obtain ⟨Y,r,d,b,e,hb⟩ := A.bits h x
  have a := sub_mem (A.sum_eigen e) (A.balance r (by omega))
  rw [sub_sub_sub_cancel_left,← sub_smul] at a
  have ne : (n:ℂ)/2+1-((∑ j, b j : ℕ):ℂ) ≠ 0 := by
    apply sub_ne_zero.mpr
    intro eq
    have t : (n:ℂ)+2 = 2*((∑ j, b j : ℕ):ℂ) := by linear_combination 2 * eq
    have u : n + 2 = 2*(∑ j, b j) := by exact_mod_cast t
    omega
  have m := Submodule.smul_mem _ ((n:ℂ)/2+1-((∑ j, b j : ℕ):ℂ))⁻¹ a
  rw [inv_smul_smul₀ ne] at m
  exact d m

#print axioms TensorJets.Operators.T_generate
#print axioms TensorJets.Operators.T_sub
#print axioms TensorJets.Operators.transfer
#print axioms TensorJets.Operators.prune
#print axioms TensorJets.Operators.annihilate
#print axioms TensorJets.Operators.eigen
#print axioms TensorJets.Operators.stable
#print axioms TensorJets.Operators.find_bit
#print axioms TensorJets.Operators.find_on
#print axioms TensorJets.Operators.bits
#print axioms TensorJets.Operators.sum_eigen
#print axioms TensorJets.Operators.total
#print axioms TensorJets.Operators.leading
#print axioms TensorJets.Operators.balance
#print axioms TensorJets.Operators.high

end TensorJets
end
