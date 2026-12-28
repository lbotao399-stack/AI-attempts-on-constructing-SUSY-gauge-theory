import XuGap.MagneticFock947
namespace XuGap.ActualNativeFockCount
noncomputable section
open scoped BigOperators
open XuGap.MagneticFock947

def occupiedCount {n:ℕ} (E:Finset (Fin n)) (o:Occupation n):ℕ :=
  ∑ i∈E, if o i then 1 else 0

theorem occupiedCount_update_self {n:ℕ} (E:Finset (Fin n)) (o:Occupation n)
    (i:Fin n) (b:Bool) (hi:i∉E):
    occupiedCount E (Function.update o i b)=occupiedCount E o:=by
  unfold occupiedCount
  apply Finset.sum_congr rfl
  intro j hj
  have hne:j≠i:=by intro h; subst j; exact hi hj
  rw [Function.update_of_ne hne]

theorem occupiedCount_update_false {n:ℕ} (E:Finset (Fin n)) (o:Occupation n)
    (i:Fin n):
    occupiedCount E o≤occupiedCount E (Function.update o i false)+1:=by
  by_cases hi:i∈E
  · unfold occupiedCount
    rw [←Finset.sum_erase_add E (fun j=>if o j then 1 else 0) hi,
        ←Finset.sum_erase_add E (fun j=>if Function.update o i false j then 1 else 0) hi]
    have he:(∑ j∈E.erase i, if o j then 1 else 0) =
        ∑ j∈E.erase i, if Function.update o i false j then 1 else 0:=by
      apply Finset.sum_congr rfl
      intro j hj
      rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
    rw [he]
    cases h:o i <;> simp [h]
  · rw [occupiedCount_update_self E o i false hi]
    omega

theorem occupiedCount_update_true {n:ℕ} (E:Finset (Fin n)) (o:Occupation n)
    (i:Fin n):
    occupiedCount E o≤occupiedCount E (Function.update o i true):=by
  unfold occupiedCount
  apply Finset.sum_le_sum
  intro j hj
  by_cases h:j=i
  · subst j; cases h:o i <;> simp [h]
  · rw [Function.update_of_ne h]

def countBounded {n:ℕ} (E:Finset (Fin n)) (m:ℕ) (f:Fock n):Prop :=
  ∀ o, m<occupiedCount E o → f o=0

def countSubmodule {n:ℕ} (E:Finset (Fin n)) (m:ℕ):Submodule ℂ (Fock n) where
  carrier:={f|countBounded E m f}
  add_mem' hf hg:=by
    intro o h
    rw [Pi.add_apply,hf o h,hg o h,add_zero]
  zero_mem':=by intro o h; rfl
  smul_mem' c f hf:=by
    intro o h
    change c*f o=0
    rw [hf o h,mul_zero]

theorem countBounded_annihilate {n:ℕ} (E:Finset (Fin n)) (m:ℕ)
    (v:Fin n→ℂ) (f:Fock n) (hf:countBounded E m f):
    countBounded E m (annihilateVec v f):=by
  change annihilateVec v f∈countSubmodule E m
  unfold annihilateVec
  rw [LinearMap.sum_apply]
  apply Submodule.sum_mem
  intro i hi
  rw [LinearMap.smul_apply]
  apply Submodule.smul_mem
  change countBounded E m (annihilate i f)
  intro o ho
  unfold annihilate
  split
  · rfl
  · rw [hf _ (lt_of_lt_of_le ho (occupiedCount_update_true E o i)),mul_zero]

theorem countBounded_create {n:ℕ} (E:Finset (Fin n)) (m:ℕ)
    (v:Fin n→ℂ) (f:Fock n) (hf:countBounded E m f):
    countBounded E (m+1) (createVec v f):=by
  change createVec v f∈countSubmodule E (m+1)
  unfold createVec
  rw [LinearMap.sum_apply]
  apply Submodule.sum_mem
  intro i hi
  rw [LinearMap.smul_apply]
  apply Submodule.smul_mem
  change countBounded E (m+1) (create i f)
  intro o ho
  unfold create
  split
  · have hn:m<occupiedCount E (Function.update o i false):=by
      have hh:=occupiedCount_update_false E o i
      omega
    rw [hf _ hn,mul_zero]
  · rfl

theorem countBounded_create_outside {n:ℕ} (E:Finset (Fin n)) (m:ℕ)
    (v:Fin n→ℂ) (hv:∀ i∈E,v i=0) (f:Fock n) (hf:countBounded E m f):
    countBounded E m (createVec v f):=by
  change createVec v f∈countSubmodule E m
  unfold createVec
  rw [LinearMap.sum_apply]
  apply Submodule.sum_mem
  intro i hi
  rw [LinearMap.smul_apply]
  by_cases hiE:i∈E
  · rw [hv i hiE,zero_smul]
    exact Submodule.zero_mem _
  · apply Submodule.smul_mem
    change countBounded E m (create i f)
    intro o ho
    unfold create
    split
    · have hh:m<occupiedCount E (Function.update o i false):=by
        rwa [occupiedCount_update_self E o i false hiE]
      rw [hf _ hh,mul_zero]
    · rfl

end
end XuGap.ActualNativeFockCount
#print axioms XuGap.ActualNativeFockCount.occupiedCount_update_self
#print axioms XuGap.ActualNativeFockCount.occupiedCount_update_false
#print axioms XuGap.ActualNativeFockCount.occupiedCount_update_true
#print axioms XuGap.ActualNativeFockCount.countBounded_annihilate
#print axioms XuGap.ActualNativeFockCount.countBounded_create
#print axioms XuGap.ActualNativeFockCount.countBounded_create_outside
