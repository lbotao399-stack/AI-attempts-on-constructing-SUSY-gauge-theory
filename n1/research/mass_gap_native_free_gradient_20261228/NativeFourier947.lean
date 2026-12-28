import Mathlib
namespace XuGap.NativeFourier947
noncomputable section
open scoped BigOperators InnerProductSpace
open Finset AddChar
variable {N:ℕ} [NeZero N]
abbrev Site := Fin 4→ZMod N

def character (k x:Site (N:=N)) : ℂ := ∏ i:Fin 4,ZMod.stdAddChar (k i*x i)

theorem stdChar_norm (z:ZMod N) : ‖ZMod.stdAddChar z‖=1 := by
  rw [ZMod.stdAddChar_apply]
  exact Circle.norm_coe _

theorem stdChar_star (z:ZMod N) : star (ZMod.stdAddChar z)=ZMod.stdAddChar (-z) := by
  have h : ZMod.stdAddChar z* ZMod.stdAddChar (-z)=1 := by rw [←map_add_eq_mul,add_neg_cancel,map_zero_eq_one]
  have h' : ZMod.stdAddChar z * star (ZMod.stdAddChar z)=1 := by
    change ZMod.stdAddChar z*starRingEnd ℂ (ZMod.stdAddChar z)=1
    rw [Complex.mul_conj',stdChar_norm]
    norm_num
  exact mul_left_cancel₀ (show ZMod.stdAddChar z≠0 from by
    intro hz; rw [hz,zero_mul] at h; norm_num at h) (h'.trans h.symm)

theorem character_mul (k x y:Site (N:=N)) :
    character k x*character k y=character k (x+y) := by
  unfold character
  rw [←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i hi
  rw [←map_add_eq_mul]
  change _=ZMod.stdAddChar (k i*(x i+y i))
  rw [mul_add]

theorem character_star (k x:Site (N:=N)) :
    star (character k x)=character k (-x) := by
  unfold character
  simp only [star_prod,stdChar_star,mul_neg,Pi.neg_apply]

theorem character_symm (k x:Site (N:=N)) : character k x=character x k := by
  unfold character
  apply Finset.prod_congr rfl
  intro i hi
  rw [mul_comm]

theorem character_norm (k x:Site (N:=N)) : ‖character k x‖=1 := by
  unfold character
  rw [norm_prod]
  simp [stdChar_norm]

theorem character_sum (k:Site (N:=N)) :
    ∑ x:Site (N:=N),character k x=if k=0 then (N:ℂ)^4 else 0 := by
  classical
  unfold character
  have hpi : (∑ x:Site (N:=N),∏ i:Fin 4,ZMod.stdAddChar (k i*x i))=
      ∏ i:Fin 4,∑ j:ZMod N,ZMod.stdAddChar (k i*j) := by
    simpa only [Fintype.piFinset_univ] using
      (Finset.sum_prod_piFinset (ι:=Fin 4) (Finset.univ:Finset (ZMod N)) (fun i j=>ZMod.stdAddChar (k i*j)))
  rw [hpi]
  have h (c:ZMod N) : (∑ x:ZMod N,ZMod.stdAddChar (c*x))=if c=0 then (N:ℂ) else 0 := by
    split_ifs with hc
    · simp [hc,ZMod.card]
    · exact sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar N hc)
  simp_rw [h]
  by_cases hk:k=0
  · subst k
    simp
  · have hi : ∃ i:Fin 4,k i≠0 := by
      by_contra hn
      push_neg at hn
      exact hk (funext hn)
    obtain ⟨i,hi⟩:=hi
    rw [if_neg hk]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

theorem character_orthogonal (k l:Site (N:=N)) :
    ∑ x:Site (N:=N),star (character k x)*character l x=if k=l then (N:ℂ)^4 else 0 := by
  simp_rw [character_symm k,character_symm l,character_star]
  have he (x:Site (N:=N)) : character x (-k)*character x l=character (l-k) x := by
    rw [character_mul,character_symm x]
    congr 1
    abel
  simp_rw [he,character_sum]
  by_cases h:k=l
  · simp [h]
  · simp [h,sub_eq_zero,eq_comm]

end
end XuGap.NativeFourier947
#print axioms XuGap.NativeFourier947.stdChar_norm
#print axioms XuGap.NativeFourier947.stdChar_star
#print axioms XuGap.NativeFourier947.character_mul
#print axioms XuGap.NativeFourier947.character_star
#print axioms XuGap.NativeFourier947.character_symm
#print axioms XuGap.NativeFourier947.character_norm
#print axioms XuGap.NativeFourier947.character_sum
#print axioms XuGap.NativeFourier947.character_orthogonal
