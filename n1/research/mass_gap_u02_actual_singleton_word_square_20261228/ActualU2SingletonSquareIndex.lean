import XuGap.ActualU2NativeWordMinorIdentity
namespace XuGap.ActualU2SingletonSquareIndex
noncomputable section
open scoped BigOperators
open ActualU2PairParticleHole ActualU2PairPfStandard ActualU2IndividualOccupationRead
open ActualU2RestrictedSquareCoefficient ActualU2SingletonOccupationTransition ActualU2OccupationWordTransition
variable {p:ℕ}
def fixedPlus (plus:Fin p→Bool) (tested:Finset (Fin p)):Finset (Fin p):=
  (Finset.univ.filter fun i=>plus i=true)\tested
theorem fixedPlus_disjoint (plus:Fin p→Bool) (tested:Finset (Fin p)):Disjoint tested (fixedPlus plus tested) := by
  rw [Finset.disjoint_left]
  intro i hi hj
  exact (Finset.mem_sdiff.mp hj).2 hi
theorem exponent_count (T:Finset (PairSlot p)) (a:Fin p):
    selectedPairExponent T a=(if (a,0)∈T then 1 else 0)+(if (a,1)∈T then 1 else 0) := by
  unfold selectedPairExponent
  rw [Finsupp.finset_sum_apply]
  have he:(∑ x∈T, Finsupp.single x.1 (1:ℕ) a)=∑ x:PairSlot p,if x∈T then if x.1=a then 1 else 0 else 0 := by
    rw [←Finset.sum_filter]
    simp [Finsupp.single_apply]
  rw [he,Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a]
  · change (∑ b:Fin 2,if (a,b)∈T then (if a=a then 1 else 0) else 0)=_
    rw [Fin.sum_univ_two]
    simp
  · intro b _ hb
    simp [hb]
  · simp
def singletonChoice (T:Finset (PairSlot p)) (a:Fin p):Fin 2 :=
  if (a,0)∈T then 0 else 1
def singletonWord (T:Finset (PairSlot p)) (tested:Finset (Fin p)):List (PairSlot p):=
  tested.toList.map fun a=>(a,singletonChoice T a)
theorem singleton_word_support (plus:Fin p→Bool) (tested:Finset (Fin p)) (T:Finset (PairSlot p))
    (h:selectedPairExponent T=requiredExponent tested (fixedPlus plus tested)):
    occupationTransition plus (singletonWord T tested) T=some (referenceLines plus) := by
  have hf:(singletonWord T tested).map Prod.fst=tested.toList := by simp [singletonWord,List.map_map,Function.comp_def]
  have hn:(List.map Prod.fst (singletonWord T tested)).Nodup := by rw [hf]; exact Finset.nodup_toList _
  have hc(a:Fin p):((if (a,0)∈T then 1 else 0)+(if (a,1)∈T then 1 else 0):ℕ)=
      (if a∈tested then 1 else 0)+(if a∈fixedPlus plus tested then 1 else 0)+(if a∈fixedPlus plus tested then 1 else 0) := by
    rw [←exponent_count, h,requiredExponent_apply]
  have htest:∀ i∈singletonWord T tested,i∈T ∧ partner i∉T := by
    intro i hi
    obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hi
    have ht:a∈tested:=by simpa using ha
    have he:=hc a
    by_cases h0:(a,(0:Fin 2))∈T <;> by_cases h1:(a,(1:Fin 2))∈T <;>
      simp [singletonChoice,partner,h0,h1,ht,fixedPlus] at he ⊢
  rw [singleton_transition_exact plus _ T hn htest]
  congr 1
  ext i
  rw [singletonResult_mem,hf]
  simp only [Finset.mem_toList]
  simp only [referenceLines,Finset.mem_filter,Finset.mem_univ,true_and]
  by_cases ht:i.1∈tested
  · simp [ht]
  · rcases i with ⟨a,b⟩
    have he:=hc a
    by_cases hp:plus a=true <;> by_cases h0:(a,(0:Fin 2))∈T <;> by_cases h1:(a,(1:Fin 2))∈T <;>
      simp [ht,hp,h0,h1,fixedPlus] at he ⊢ <;> fin_cases b <;> simp_all
#print axioms fixedPlus_disjoint
#print axioms exponent_count
#print axioms singleton_word_support
end
end XuGap.ActualU2SingletonSquareIndex
