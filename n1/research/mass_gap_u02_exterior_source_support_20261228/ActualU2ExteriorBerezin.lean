import XuGap.ActualU2SourceRank
import Mathlib.LinearAlgebra.ExteriorAlgebra.OfAlternating
namespace XuGap.ActualU2ExteriorBerezin
noncomputable section
open scoped Matrix BigOperators
open ActualFiniteSU2OverlapU01 ActualU2OrderedSourceCongruence
abbrev Ext (N:ℕ):=ExteriorAlgebra ℂ (Fin N→ℂ)
def berezinGrades (N:ℕ) (d:ℕ) : (Fin N→ℂ) [⋀^Fin d]→ₗ[ℂ] ℂ :=
  if h:d=N then h.symm ▸ (Matrix.detRowAlternating : (Fin N→ℂ) [⋀^Fin N]→ₗ[ℂ] ℂ) else 0
def berezin (N:ℕ) : Ext N→ₗ[ℂ]ℂ:= ExteriorAlgebra.liftAlternating (berezinGrades N)
theorem berezin_top (N:ℕ) (f:Fin N→Fin N→ℂ) :
    berezin N (ExteriorAlgebra.ιMulti ℂ N f)=Matrix.det f := by
  rw [berezin,ExteriorAlgebra.liftAlternating_apply_ιMulti]
  simp [berezinGrades]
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
  simp [Units.smul_def,zsmul_eq_mul]
theorem berezin_basis_noninjective (N:ℕ) (f:Fin N→Fin N) (h:¬Function.Injective f) :
    berezin N (ExteriorAlgebra.ιMulti ℂ N (fun j=>Pi.single (f j) (1:ℂ)))=0 := by
  rw [Function.Injective] at h
  push_neg at h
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
  rw [orderedWord_alternating,wordAlternating_apply]
  simp only [exteriorExpandedGaussian,map_smul,map_sum,Pi.basisFun_apply,rowLin_single,Matrix.toBilin'_single,smul_eq_mul]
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
#print axioms berezin_top
#print axioms berezin_other_degree
#print axioms exterior_concat
#print axioms berezin_basis_perm
#print axioms berezin_basis_noninjective
#print axioms berezin_expansion_agrees
end
end XuGap.ActualU2ExteriorBerezin
