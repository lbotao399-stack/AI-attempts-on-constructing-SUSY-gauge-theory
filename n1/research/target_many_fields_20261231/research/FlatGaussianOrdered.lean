import ActualBerezinOrientation
import Mathlib.LinearAlgebra.ExteriorAlgebra.OfAlternating

/-! Narrow port of the original U02 finite ordered Gaussian coefficient
proof. The archived proof slices are from the original 4.19 project at
main 79291abed; see PORT_SCOPE.md. No old Ward or Fock machinery is imported
or claimed ported. -/
set_option linter.unnecessarySeqFocus false
namespace Step17Source.Occupied.Flat
noncomputable section
open scoped Matrix BigOperators
open XuGap.ActualFiniteSU2OverlapU01
abbrev Vec (N:ℕ):=Fin N→ℂ
def wordSlots (k r:ℕ) : Fin k ⊕ (Fin r × Fin 2) ≃ Fin (k+r*2) :=
  (Equiv.sumCongr (Equiv.refl _) finProdFinEquiv).trans finSumFinEquiv


theorem orderedWord_sum (k r:ℕ) (A:Matrix (Fin (k+r*2)) (Fin (k+r*2)) ℂ)
    (f:Fin k→Fin (k+r*2)→ℂ) :
    orderedWord (k+r*2) k A f =
      ((2:ℂ)^r*(Nat.factorial r:ℂ))⁻¹ *
      ∑ π : Equiv.Perm (Fin (k+r*2)), ((Equiv.Perm.sign π:ℤ):ℂ) *
        ((∏ j : Fin k, f j (π (wordSlots k r (.inl j)))) *
          ∏ j : Fin r, A (π (wordSlots k r (.inr (j,0)))) (π (wordSlots k r (.inr (j,1))))) := by
  by_cases hN:k+r*2=0
  · have hk:k=0 := by omega
    have hr:r=0 := by omega
    subst k; subst r
    simp [orderedWord]
  have hk : k≤k+r*2 := by omega
  have hr : ((k+r*2)-k)%2=0 := by omega
  unfold orderedWord
  rw [dif_neg hN,if_pos ⟨hk,hr⟩]
  have hrr : (k+r*2-k)/2=r := by omega
  simp only [hrr]
  rw [div_eq_mul_inv,mul_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro π _
  rw [mul_assoc]
  apply congrArg (fun z => ((Equiv.Perm.sign π:ℤ):ℂ)*z)
  congr 1
  · apply Finset.prod_congr rfl
    intro j _
    have h1 : j.val<k+r*2 := j.isLt.trans_le hk
    congr 2
    apply Fin.ext
    simp [wordSlots,finSumFinEquiv,Nat.mod_eq_of_lt h1]
  · apply Fintype.prod_equiv (finCongr hrr)
    intro j
    have hj:j.val<r := by have:=j.isLt; omega
    have h0:k+2*j.val<k+r*2 := by omega
    have h1:k+2*j.val+1<k+r*2 := by omega
    congr 2 <;> apply Fin.ext <;>
      simp [wordSlots,finProdFinEquiv,finSumFinEquiv,Nat.mod_eq_of_lt h0,Nat.mod_eq_of_lt h1] <;> omega

abbrev Ext (N:ℕ):=ExteriorAlgebra ℂ (Fin N→ℂ)
def berezinGrades (N:ℕ) (d:ℕ) : (Fin N→ℂ) [⋀^Fin d]→ₗ[ℂ] ℂ :=
  if h:d=N then h.symm ▸ (Matrix.detRowAlternating : (Fin N→ℂ) [⋀^Fin N]→ₗ[ℂ] ℂ) else 0
def berezin (N:ℕ) : Ext N→ₗ[ℂ]ℂ:= ExteriorAlgebra.liftAlternating (berezinGrades N)
theorem berezin_top (N:ℕ) (f:Fin N→Fin N→ℂ) :
    berezin N (ExteriorAlgebra.ιMulti ℂ N f)=Matrix.det f := by
  rw [berezin,ExteriorAlgebra.liftAlternating_apply_ιMulti]
  simp [berezinGrades]
  rfl
theorem berezin_other_degree (N d:ℕ) (h:d≠N) (f:Fin d→Fin N→ℂ) :
    berezin N (ExteriorAlgebra.ιMulti ℂ d f)=0 := by
  rw [berezin,ExteriorAlgebra.liftAlternating_apply_ιMulti]
  simp [berezinGrades,h]
theorem exterior_concat {N a b:ℕ} (f:Fin a→Fin N→ℂ) (g:Fin b→Fin N→ℂ) :
    ExteriorAlgebra.ιMulti ℂ (a+b) (Fin.append f g)=
      ExteriorAlgebra.ιMulti ℂ a f*ExteriorAlgebra.ιMulti ℂ b g := by
  simp only [ExteriorAlgebra.ιMulti_apply,←List.prod_append]
  congr 1
  rw [←List.ofFn_fin_append]
  congr 1
  funext i
  refine Fin.addCases (fun j=>?_) (fun j=>?_) i <;> simp [Fin.append_left,Fin.append_right]
theorem berezin_basis_perm (N:ℕ) (π:Equiv.Perm (Fin N)) :
    berezin N (ExteriorAlgebra.ιMulti ℂ N (fun j=>Pi.single (π j) (1:ℂ)))=((Equiv.Perm.sign π:ℤ):ℂ) := by
  rw [berezin_top]
  have hh : (fun j=>Pi.single (π j) (1:ℂ)) = (1:Matrix (Fin N) (Fin N) ℂ).submatrix π id := by
    ext i j
    simp [Pi.single_apply,Matrix.submatrix_apply,Matrix.one_apply,eq_comm]
  rw [hh,Matrix.det_permute,Matrix.det_one]
  simp
theorem berezin_basis_noninjective (N:ℕ) (f:Fin N→Fin N) (h:¬Function.Injective f) :
    berezin N (ExteriorAlgebra.ιMulti ℂ N (fun j=>Pi.single (f j) (1:ℂ)))=0 := by
  rw [Function.Injective] at h
  push Not at h
  obtain ⟨i,j,hij,hne⟩:=h
  rw [berezin,ExteriorAlgebra.liftAlternating_apply_ιMulti]
  exact AlternatingMap.map_eq_zero_of_eq _ _ (by rw [hij]) hne
def exteriorExpandedGaussian (k r:ℕ) (A:Matrix (Fin (k+r*2)) (Fin (k+r*2)) ℂ)
    (f:Fin k→Fin (k+r*2)→ℂ) : Ext (k+r*2) :=
  ((2:ℂ)^r*(Nat.factorial r:ℂ))⁻¹ •
    ∑ g : Fin (k+r*2)→Fin (k+r*2),
      ((∏ j:Fin k,f j (g (wordSlots k r (.inl j))))*
      ∏ j:Fin r,A (g (wordSlots k r (.inr (j,0)))) (g (wordSlots k r (.inr (j,1))))) •
        ExteriorAlgebra.ιMulti ℂ (k+r*2) (fun j=>Pi.single (g j) (1:ℂ))
theorem berezin_expansion_agrees (k r:ℕ) (A:Matrix (Fin (k+r*2)) (Fin (k+r*2)) ℂ)
    (f:Fin k→Fin (k+r*2)→ℂ) :
    berezin _ (exteriorExpandedGaussian k r A f)=orderedWord (k+r*2) k A f := by
  rw [orderedWord_sum]
  simp only [exteriorExpandedGaussian,map_smul,map_sum,smul_eq_mul]
  congr 1
  let N:=k+r*2
  let w : (Fin N→Fin N)→ℂ := fun g=>((∏ j:Fin k,f j (g (wordSlots k r (.inl j))))*
      ∏ j:Fin r,A (g (wordSlots k r (.inr (j,0)))) (g (wordSlots k r (.inr (j,1)))))
  change (∑ g:Fin N→Fin N,w g*berezin N (ExteriorAlgebra.ιMulti ℂ N (fun j=>Pi.single (g j) (1:ℂ))))=
    ∑ π:Equiv.Perm (Fin N), ((Equiv.Perm.sign π:ℤ):ℂ)*w π
  let v : (Fin N→Fin N)→ℂ := fun g=>w g*berezin N (ExteriorAlgebra.ιMulti ℂ N (fun j=>Pi.single (g j) (1:ℂ)))
  let e : {g : Fin N→Fin N // Function.Injective g} ≃ Equiv.Perm (Fin N) :=
    ⟨fun g=>Equiv.ofBijective g.val ((Finite.injective_iff_bijective).mp g.property),
      fun π=>⟨π,π.injective⟩,fun g=>Subtype.ext rfl,fun π=>Equiv.ext (fun _=>rfl)⟩
  change (∑ g,v g)=_
  calc
    _ = ∑ g ∈ Finset.univ.filter Function.Injective,v g := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro g _ hg
      have h : ¬Function.Injective g := by simpa using hg
      simp [v,berezin_basis_noninjective N g h]
    _ = ∑ g : {g : Fin N→Fin N // Function.Injective g},v g.val := by
      exact Finset.sum_subtype _ (by simp) _
    _ = _ := by
      apply Fintype.sum_equiv e
      intro g
      change w (e g) * berezin N (ExteriorAlgebra.ιMulti ℂ N (fun j=>Pi.single ((e g) j) (1:ℂ)))=_
      rw [berezin_basis_perm,mul_comm]
def basisV {N:ℕ} (i:Fin N):Vec N:=Pi.single i 1
def letter {N:ℕ} (i:Fin N):Ext N:=ExteriorAlgebra.ι ℂ (basisV i)
theorem basisV_expand {N:ℕ} (v:Vec N) : (∑ i,v i • basisV i)=v := by
  funext j
  simp [basisV,Pi.single_apply,mul_ite]
theorem exterior_wedge_expand {N k:ℕ} (f:Fin k→Vec N):
    ExteriorAlgebra.ιMulti ℂ k f =
      ∑ g:Fin k→Fin N,(∏ j,f j (g j)) • ExteriorAlgebra.ιMulti ℂ k (fun j=>basisV (g j)) := by
  let F:MultilinearMap ℂ (fun _:Fin k=>Vec N) (Ext N):=(ExteriorAlgebra.ιMulti ℂ k).toMultilinearMap
  change F f=_
  have hf:f=fun j=>∑ i,(f j i)•basisV i := funext (fun j=>(basisV_expand (f j)).symm)
  calc
    _ = F (fun j=>∑ i,(f j i)•basisV i) := congrArg F hf
    _ = ∑ g:Fin k→Fin N,F (fun j=>(f j (g j)) • basisV (g j)) := F.map_sum _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro g _
      exact F.map_smul_univ _ _
def quadraticSum {N:ℕ} (A:Matrix (Fin N) (Fin N) ℂ):Ext N :=
  ∑ j:Fin N×Fin N,(A j.1 j.2) • (letter j.1*letter j.2)
def choicePair {N r:ℕ} (g:Fin r→Fin N×Fin N) (j:Fin (r*2)) : Fin N :=
  let p:Fin r×Fin 2:=finProdFinEquiv.symm j
  if p.2=0 then (g p.1).1 else (g p.1).2
theorem pair_flatten {N r:ℕ} (g:Fin r→Fin N×Fin N):
    (List.ofFn (fun j=>letter (g j).1 * letter (g j).2)).prod=
      ExteriorAlgebra.ιMulti ℂ (r*2) (fun j=>basisV (choicePair g j)) := by
  rw [ExteriorAlgebra.ιMulti_apply,List.ofFn_mul]
  rw [List.prod_flatten]
  congr 1
  simp only [List.map_ofFn]
  congr 1
  funext j
  simp only [List.ofFn_succ,List.ofFn_zero]
  simp only [Function.comp_apply,List.prod_cons,List.prod_nil,mul_one]
  have h0 : choicePair g ⟨j.val*2,by have:=j.isLt; omega⟩=(g j).1 := by
    rw [show (⟨j.val*2,by have:=j.isLt; omega⟩:Fin (r*2))=finProdFinEquiv (j,0) from by
      apply Fin.ext
      simp [finProdFinEquiv]; omega]
    simp [choicePair]
  have h1 : choicePair g ⟨j.val*2+1,by have:=j.isLt; omega⟩=(g j).2 := by
    rw [show (⟨j.val*2+1,by have:=j.isLt; omega⟩:Fin (r*2))=finProdFinEquiv (j,1) from by
      apply Fin.ext
      simp [finProdFinEquiv]; omega]
    simp [choicePair]
  simp [letter,h0,h1]
theorem quadratic_power_expand {N r:ℕ} (A:Matrix (Fin N) (Fin N) ℂ):
    quadraticSum A^r =
      ∑ g:Fin r→Fin N×Fin N,(∏ j,A (g j).1 (g j).2) •
        ExteriorAlgebra.ιMulti ℂ (r*2) (fun j=>basisV (choicePair g j)) := by
  let F:=MultilinearMap.mkPiAlgebraFin ℂ r (Ext N)
  have h1:F (fun _=>quadraticSum A)=quadraticSum A^r := by
    simp [F,MultilinearMap.mkPiAlgebraFin_apply,List.ofFn_const,List.prod_replicate]
  rw [←h1]
  unfold quadraticSum
  rw [F.map_sum]
  apply Finset.sum_congr rfl
  intro g _
  rw [F.map_smul_univ]
  congr 1
  exact pair_flatten g
def choiceEquiv (N k r:ℕ) :
    ((Fin k→Fin N) × (Fin r→Fin N×Fin N)) ≃ (Fin (k+r*2)→Fin N) where
  toFun g:=Fin.append g.1 (choicePair g.2)
  invFun g:=(fun j=>g (wordSlots k r (.inl j)),fun j=>(g (wordSlots k r (.inr (j,0))),g (wordSlots k r (.inr (j,1)))))
  left_inv g:=by
    apply Prod.ext
    · funext j
      change Fin.append g.1 (choicePair g.2) (wordSlots k r (.inl j))=_
      rw [show wordSlots k r (.inl j)=Fin.castAdd (r*2) j from rfl,Fin.append_left]
    · funext j
      apply Prod.ext
      · change Fin.append g.1 (choicePair g.2) (wordSlots k r (.inr (j,0)))=_
        rw [show wordSlots k r (.inr (j,0))=Fin.natAdd k (finProdFinEquiv (j,0)) from rfl,Fin.append_right]
        simp [choicePair]
      · change Fin.append g.1 (choicePair g.2) (wordSlots k r (.inr (j,1)))=_
        rw [show wordSlots k r (.inr (j,1))=Fin.natAdd k (finProdFinEquiv (j,1)) from rfl,Fin.append_right]
        simp [choicePair]
  right_inv g:=by
    funext j
    obtain ⟨a,rfl⟩:=(wordSlots k r).surjective j
    rcases a with a|⟨a,b⟩
    · change Fin.append _ _ (wordSlots k r (.inl a))=_
      rw [show wordSlots k r (.inl a)=Fin.castAdd (r*2) a from rfl,Fin.append_left]
      rfl
    · change Fin.append _ _ (wordSlots k r (.inr (a,b)))=_
      rw [show wordSlots k r (.inr (a,b))=Fin.natAdd k (finProdFinEquiv (a,b)) from rfl,Fin.append_right]
      fin_cases b <;> simp [choicePair] <;> rfl

theorem expanded_gaussian_is_product (k r:ℕ) (A:Matrix (Fin (k+r*2)) (Fin (k+r*2)) ℂ)
    (f:Fin k→Vec (k+r*2)) :
    exteriorExpandedGaussian k r A f=
      ((2:ℂ)^r*(r.factorial:ℂ))⁻¹ • (ExteriorAlgebra.ιMulti ℂ k f*quadraticSum A^r) := by
  unfold exteriorExpandedGaussian
  apply congrArg (fun x:Ext (k+r*2)=>((2:ℂ)^r*(r.factorial:ℂ))⁻¹ • x)
  rw [exterior_wedge_expand,quadratic_power_expand]
  simp only [Finset.sum_mul,Finset.mul_sum,smul_mul_assoc,mul_smul_comm,smul_smul,Finset.smul_sum]
  let H : ((Fin r→Fin (k+r*2)×Fin (k+r*2))×(Fin k→Fin (k+r*2)))→Ext (k+r*2) := fun h=>
    ((∏ j,A (h.1 j).1 (h.1 j).2)*(∏ j,f j (h.2 j))) • (ExteriorAlgebra.ιMulti ℂ k (fun j=>basisV (h.2 j))*ExteriorAlgebra.ιMulti ℂ (r*2) (fun j=>basisV (choicePair h.1 j)))
  change _ = ∑ x,∑ y,H (x,y)
  rw [←Fintype.sum_prod_type H]
  let e:=choiceEquiv (k+r*2) k r
  let E:= (Equiv.prodComm (Fin r→Fin (k+r*2)×Fin (k+r*2)) (Fin k→Fin (k+r*2))).trans e
  apply Fintype.sum_equiv E.symm
  intro g
  let h:=e.symm g
  change ((∏ j,f j (g (wordSlots k r (.inl j))))*∏ j,A (g (wordSlots k r (.inr (j,0)))) (g (wordSlots k r (.inr (j,1))))) •
    ExteriorAlgebra.ιMulti ℂ (k+r*2) (fun j=>basisV (g j))=
      ((∏ j,A (h.2 j).1 (h.2 j).2)*(∏ j,f j (h.1 j))) •
        (ExteriorAlgebra.ιMulti ℂ k (fun j=>basisV (h.1 j)) *
          ExteriorAlgebra.ιMulti ℂ (r*2) (fun j=>basisV (choicePair h.2 j)))
  have hh : g=Fin.append h.1 (choicePair h.2) := (e.apply_symm_apply g).symm
  rw [←exterior_concat,mul_comm (∏ j,A (h.2 j).1 (h.2 j).2)]
  congr 1
  have he : (fun j=>basisV (g j))=Fin.append (fun j=>basisV (h.1 j)) (fun j=>basisV (choicePair h.2 j)) := by
    funext j
    rw [hh]
    refine Fin.addCases (fun a=>?_) (fun a=>?_) j <;> simp [Fin.append_left,Fin.append_right]
  rw [he]
theorem ordered_word_gaussian_product (k r:ℕ) (A:Matrix (Fin (k+r*2)) (Fin (k+r*2)) ℂ)
    (f:Fin k→Vec (k+r*2)) :
    orderedWord (k+r*2) k A f =
      berezin _ (((2:ℂ)^r*(r.factorial:ℂ))⁻¹ • (ExteriorAlgebra.ιMulti ℂ k f*quadraticSum A^r)) := by
  rw [←expanded_gaussian_is_product,berezin_expansion_agrees]
theorem source_word_invalid (N k:ℕ) (A:Matrix (Fin N) (Fin N) ℂ)
    (f:Fin k→Fin N→ℂ) (h:¬(k≤N ∧ (N-k)%2=0)) :
    orderedWord N k A f=0 := by
  by_cases hN:N=0
  · subst N
    have hk:k≠0 := by intro hh; subst k; exact h (by simp)
    simp [orderedWord,hk]
  · simp [orderedWord,hN,h]

def gaussianQ {N:ℕ} (A:Matrix (Fin N) (Fin N) ℂ):Ext N := (1/2:ℂ) • quadraticSum A
def gaussianExp (A:Matrix (Fin N) (Fin N) ℂ) (m:ℕ):Ext N :=
    ∑ r ∈ Finset.range (m+1), (r.factorial:ℂ)⁻¹ • gaussianQ A^r
def gaussianIntegralAt {N:ℕ} (A:Matrix (Fin N) (Fin N) ℂ) (m:ℕ):Ext N→ₗ[ℂ]ℂ :=
    (berezin N).comp (LinearMap.mulRight ℂ (gaussianExp A m))
theorem gaussian_read_other_degree {N k r:ℕ} (A:Matrix (Fin N) (Fin N) ℂ) (f:Fin k→Vec N) (h:k+r*2≠N) :
    berezin N (ExteriorAlgebra.ιMulti ℂ k f*gaussianQ A^r)=0 := by
  rw [gaussianQ,smul_pow,mul_smul_comm,map_smul,quadratic_power_expand,Finset.mul_sum,map_sum]
  have hz : ∀ g:Fin r→Fin N×Fin N,
      berezin N (ExteriorAlgebra.ιMulti ℂ k f*ExteriorAlgebra.ιMulti ℂ (r*2) (fun j=>basisV (choicePair g j)))=0 := by
    intro g
    rw [←exterior_concat,berezin_other_degree _ _ h]
  simp [map_smul,hz]
theorem gaussian_read_valid (k r m : ℕ) (hr : r ≤ m) (A:Matrix (Fin (k+r*2)) (Fin (k+r*2)) ℂ)
    (f:Fin k→Vec (k+r*2)):
    gaussianIntegralAt A m (ExteriorAlgebra.ιMulti ℂ k f)=orderedWord (k+r*2) k A f := by
  change berezin _ (ExteriorAlgebra.ιMulti ℂ k f*gaussianExp A m)=_
  unfold gaussianExp
  rw [Finset.mul_sum,map_sum,Finset.sum_eq_single r]
  · rw [ordered_word_gaussian_product]
    rw [gaussianQ,smul_pow,mul_smul_comm,mul_smul_comm,smul_smul]
    congr 1
    congr 1
    rw [div_eq_mul_inv,one_mul,inv_pow,mul_inv]
    ring
  · intro j hj hjr
    rw [mul_smul_comm,map_smul,gaussian_read_other_degree A f (by omega),smul_zero]
  · intro h
    exact False.elim (h (Finset.mem_range.mpr (by omega)))
theorem gaussian_read_invalid {N k m:ℕ} (A:Matrix (Fin N) (Fin N) ℂ) (f:Fin k→Vec N)
    (h:¬(k≤N ∧ (N-k)%2=0)):
    gaussianIntegralAt A m (ExteriorAlgebra.ιMulti ℂ k f)=orderedWord N k A f := by
  rw [source_word_invalid N k A f h]
  change berezin _ (ExteriorAlgebra.ιMulti ℂ k f*gaussianExp A m)=0
  unfold gaussianExp
  rw [Finset.mul_sum,map_sum]
  apply Finset.sum_eq_zero
  intro j _
  rw [mul_smul_comm,map_smul,gaussian_read_other_degree A f (by omega),smul_zero]

theorem gaussian_read_full {N k : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (f : Fin k → Vec N) :
    gaussianIntegralAt A N (ExteriorAlgebra.ιMulti ℂ k f) = orderedWord N k A f := by
  by_cases h:k≤N ∧ (N-k)%2=0
  · obtain ⟨r,hr⟩ : ∃ r:ℕ,N=k+r*2 := ⟨(N-k)/2,by omega⟩
    subst N
    exact gaussian_read_valid k r _ (by omega) A f
  · exact gaussian_read_invalid A f h

end
end Step17Source.Occupied.Flat

#print axioms Step17Source.Occupied.Flat.orderedWord_sum
#print axioms Step17Source.Occupied.Flat.berezin_top
#print axioms Step17Source.Occupied.Flat.berezin_other_degree
#print axioms Step17Source.Occupied.Flat.exterior_concat
#print axioms Step17Source.Occupied.Flat.berezin_basis_perm
#print axioms Step17Source.Occupied.Flat.berezin_basis_noninjective
#print axioms Step17Source.Occupied.Flat.berezin_expansion_agrees
#print axioms Step17Source.Occupied.Flat.basisV_expand
#print axioms Step17Source.Occupied.Flat.exterior_wedge_expand
#print axioms Step17Source.Occupied.Flat.pair_flatten
#print axioms Step17Source.Occupied.Flat.quadratic_power_expand
#print axioms Step17Source.Occupied.Flat.choiceEquiv
#print axioms Step17Source.Occupied.Flat.expanded_gaussian_is_product
#print axioms Step17Source.Occupied.Flat.ordered_word_gaussian_product
#print axioms Step17Source.Occupied.Flat.source_word_invalid
#print axioms Step17Source.Occupied.Flat.gaussian_read_other_degree
#print axioms Step17Source.Occupied.Flat.gaussian_read_valid
#print axioms Step17Source.Occupied.Flat.gaussian_read_invalid
#print axioms Step17Source.Occupied.Flat.gaussian_read_full
