import XuGap.ActualU2BerezinAnnihilation
import Mathlib.LinearAlgebra.Multilinear.Basis
namespace XuGap.ActualU2GaussianWardUniqueness
noncomputable section
open scoped Matrix BigOperators
open ActualU2ExteriorBerezin ActualU2ExteriorCAR ActualU2BerezinAnnihilation
open CliffordAlgebra ExteriorAlgebra
theorem annihilation_word_zero (N d:ℕ) (l:Module.Dual ℂ (Vec N)) (v:Fin d→Vec N)
    (h:∀ i,l (v i)=0) : annihilation l (ExteriorAlgebra.ιMulti ℂ d v)=0 := by
  induction d with
  | zero => rw [ExteriorAlgebra.ιMulti_zero_apply,annihilation_apply,contractLeft_one]
  | succ d ih =>
    rw [ExteriorAlgebra.ιMulti_succ_apply,annihilation_apply,contractLeft_ι_mul,h]
    change (0:ℂ) • _ - ExteriorAlgebra.ι ℂ (v 0) * annihilation l (ExteriorAlgebra.ιMulti ℂ d (Matrix.vecTail v))=0
    rw [ih (Matrix.vecTail v) (fun i=>h i.succ),zero_smul,mul_zero,sub_zero]
theorem top_form_unique (N:ℕ) (F G:Ext N→ₗ[ℂ]ℂ)
    (h:F (ExteriorAlgebra.ιMulti ℂ N (Pi.basisFun ℂ (Fin N)))=
      G (ExteriorAlgebra.ιMulti ℂ N (Pi.basisFun ℂ (Fin N)))) (v:Fin N→Vec N) :
    F (ExteriorAlgebra.ιMulti ℂ N v)=G (ExteriorAlgebra.ιMulti ℂ N v) := by
  let f:=F.compAlternatingMap (ExteriorAlgebra.ιMulti ℂ N)
  let g:=G.compAlternatingMap (ExteriorAlgebra.ιMulti ℂ N)
  have he:f=g := by
    rw [AlternatingMap.eq_smul_basis_det (Pi.basisFun ℂ (Fin N)) f,
      AlternatingMap.eq_smul_basis_det (Pi.basisFun ℂ (Fin N)) g]
    congr 1
  exact congrArg (fun F:(Vec N) [⋀^Fin N]→ₗ[ℂ]ℂ=>F v) he

theorem gaussian_ward_unique (N:ℕ) (A:Vec N→ₗ[ℂ]Vec N) (F G:Ext N→ₗ[ℂ]ℂ)
    (hF:∀ i:Fin N,∀ x:Ext N,F (annihilation (LinearMap.proj i) x)=
      F (creation (A (Pi.basisFun ℂ (Fin N) i)) x))
    (hG:∀ i:Fin N,∀ x:Ext N,G (annihilation (LinearMap.proj i) x)=
      G (creation (A (Pi.basisFun ℂ (Fin N) i)) x))
    (ht:F (ExteriorAlgebra.ιMulti ℂ N (Pi.basisFun ℂ (Fin N)))=
      G (ExteriorAlgebra.ιMulti ℂ N (Pi.basisFun ℂ (Fin N)))) : F=G := by
  have haux (m:ℕ) : ∀ d:ℕ,N+1-d=m→∀ v:Fin d→Vec N,
      F (ExteriorAlgebra.ιMulti ℂ d v)=G (ExteriorAlgebra.ιMulti ℂ d v) := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro d hm v
      by_cases hd:N<d
      · rw [exterior_above_dimension_zero N d hd,map_zero,map_zero]
      by_cases he:d=N
      · subst d
        exact top_form_unique N F G ht v
      let f:=F.compAlternatingMap (ExteriorAlgebra.ιMulti ℂ d)
      let g:=G.compAlternatingMap (ExteriorAlgebra.ιMulti ℂ d)
      have hfg:f=g := by
        apply AlternatingMap.coe_multilinearMap_injective
        apply Module.Basis.ext_multilinear (fun _ => Pi.basisFun ℂ (Fin N))
        intro a
        simp only [AlternatingMap.coe_multilinearMap,LinearMap.compAlternatingMap_apply,Pi.basisFun_apply,f,g]
        change F (ExteriorAlgebra.ιMulti ℂ d (fun j=>Pi.single (a j) (1:ℂ)))=
          G (ExteriorAlgebra.ιMulti ℂ d (fun j=>Pi.single (a j) (1:ℂ)))
        by_cases ha:Function.Injective a
        · have hnot : ¬Function.Surjective a := by
            intro hh
            have hcard:=Fintype.card_le_of_surjective a hh
            simp at hcard
            omega
          rw [Function.Surjective] at hnot
          push Not at hnot
          obtain ⟨i,hi⟩:=hnot
          let x:=ExteriorAlgebra.ιMulti ℂ d (fun j=>(Pi.single (a j) (1:ℂ):Vec N))
          have hx:annihilation (LinearMap.proj i) x=0 := by
            apply annihilation_word_zero
            intro j
            simp [Pi.single_apply,Ne.symm (hi j)]
          have ha1 : annihilation (LinearMap.proj i) (creation (Pi.basisFun ℂ (Fin N) i) x)=x := by
            rw [annihilation_apply, creation_apply,contractLeft_ι_mul]
            change ((Pi.basisFun ℂ (Fin N) i) i) • x - ExteriorAlgebra.ι ℂ (Pi.basisFun ℂ (Fin N) i) * annihilation (LinearMap.proj i) x=_
            rw [hx,mul_zero,sub_zero]
            simp
          have hf1:=hF i (creation (Pi.basisFun ℂ (Fin N) i) x)
          have hg1:=hG i (creation (Pi.basisFun ℂ (Fin N) i) x)
          rw [ha1] at hf1 hg1
          change F x=G x
          rw [hf1,hg1]
          have hh:=ih (N+1-(d+2)) (by omega) (d+2) rfl
            (Fin.cons (A (Pi.basisFun ℂ (Fin N) i)) (Fin.cons (Pi.basisFun ℂ (Fin N) i) (fun j=>Pi.single (a j) (1:ℂ))))
          simpa [ExteriorAlgebra.ιMulti_succ_apply,Matrix.vecTail,Function.comp_def,creation_apply,x] using hh
        · rw [Function.Injective] at ha
          push Not at ha
          obtain ⟨i,j,hij,hne⟩:=ha
          have hz : ExteriorAlgebra.ιMulti ℂ d (fun j=>(Pi.single (a j) (1:ℂ):Vec N))=0 :=
            AlternatingMap.map_eq_zero_of_eq _ _ (by rw [hij]) hne
          rw [hz,map_zero,map_zero]
      exact congrArg (fun F:(Vec N) [⋀^Fin d]→ₗ[ℂ]ℂ=>F v) hfg
  apply ExteriorAlgebra.lhom_ext
  intro d
  apply AlternatingMap.ext
  intro v
  exact haux (N+1-d) d rfl v
#print axioms annihilation_word_zero
#print axioms top_form_unique
#print axioms gaussian_ward_unique
end
end XuGap.ActualU2GaussianWardUniqueness
