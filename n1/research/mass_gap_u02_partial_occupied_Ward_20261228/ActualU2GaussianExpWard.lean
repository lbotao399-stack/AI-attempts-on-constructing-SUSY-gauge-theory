import XuGap.ActualU2GaussianDifferential
namespace XuGap.ActualU2GaussianExpWard
noncomputable section
open scoped Matrix BigOperators
open CliffordAlgebra ExteriorAlgebra ActualU2ExteriorBerezin ActualU2ExteriorCAR ActualU2BerezinAnnihilation
open ActualU2ExteriorGaussianExpansion ActualU2ExteriorDerivation ActualU2GaussianDifferential
open ActualFiniteSU2OverlapU01
variable {N:ℕ}
def gaussianExp (A:Matrix (Fin N) (Fin N) ℂ) (m:ℕ):Ext N :=
    ∑ r ∈ Finset.range (m+1), (r.factorial:ℂ)⁻¹ • gaussianQ A^r
theorem gaussianExp_zero (A:Matrix (Fin N) (Fin N) ℂ):gaussianExp A 0=1 := by simp [gaussianExp]
theorem gaussianExp_succ (A:Matrix (Fin N) (Fin N) ℂ) (m:ℕ):
    gaussianExp A (m+1)=gaussianExp A m+((m+1).factorial:ℂ)⁻¹ • gaussianQ A^(m+1) := by
  rw [gaussianExp,gaussianExp,Finset.sum_range_succ]
theorem ann_gaussianExp_succ (A:Matrix (Fin N) (Fin N) ℂ) (hA:Aᵀ= -A) (i:Fin N) (m:ℕ):
    annihilation (LinearMap.proj i) (gaussianExp A (m+1))=
      -(ExteriorAlgebra.ι ℂ (A *ᵥ basisV i)*gaussianExp A m) := by
  induction m with
  | zero =>
    rw [gaussianExp_succ,gaussianExp_zero]
    simp [annihilation_apply,contractLeft_one,←annihilation_apply,ann_gaussianQ A hA i]
    exact contractLeft_one _ _
  | succ m ih =>
    rw [gaussianExp_succ, map_add,map_smul,ih,ann_gaussian_pow A hA i (m+1)]
    rw [gaussianExp_succ,mul_add,mul_smul_comm,neg_add,smul_smul]
    have hn : ((m+1).factorial:ℂ)≠0 := by exact_mod_cast Nat.factorial_ne_zero (m+1)
    have hh : (m+1:ℂ)+1≠0 := by
      have h : (m+1+1:ℕ)≠0 := by omega
      exact_mod_cast h
    have he : (((m+1)+1).factorial:ℂ)⁻¹ * -((m+1:ℂ)+1)= -((m+1).factorial:ℂ)⁻¹ := by
      rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
      field_simp [hn,hh]
      ring
    push_cast
    rw [←neg_add,he,neg_smul,neg_add]
theorem gaussian_top_extra_zero (A:Matrix (Fin N) (Fin N) ℂ) (v:Vec N) (m:ℕ) (h:N<2*m+1):
    ExteriorAlgebra.ι ℂ v*gaussianQ A^m=0 := by
  rw [gaussianQ,smul_pow,mul_smul_comm,quadratic_power_expand,Finset.mul_sum]
  have hz : ∀ g:Fin m→Fin N×Fin N,
      ExteriorAlgebra.ι ℂ v*ExteriorAlgebra.ιMulti ℂ (m*2) (fun j=>basisV (choicePair g j))=0 := by
    intro g
    have h1 : ExteriorAlgebra.ιMulti ℂ (m*2+1) (Fin.cons v (fun j=>basisV (choicePair g j)))=
        ExteriorAlgebra.ι ℂ v*ExteriorAlgebra.ιMulti ℂ (m*2) (fun j=>basisV (choicePair g j)) := by
      rw [ExteriorAlgebra.ιMulti_succ_apply]
      simp [Matrix.vecTail,Function.comp_def]
    rw [←h1]
    exact exterior_above_dimension_zero N _ (by omega) _
  simp [mul_smul_comm,hz]
theorem ann_gaussianExp_full (m:ℕ) (A:Matrix (Fin (2*m)) (Fin (2*m)) ℂ)
    (hA:Aᵀ= -A) (i:Fin (2*m)):
    annihilation (LinearMap.proj i) (gaussianExp A m)=
      -(ExteriorAlgebra.ι ℂ (A *ᵥ basisV i)*gaussianExp A m) := by
  cases m with
  | zero => exact i.elim0
  | succ m =>
    rw [ann_gaussianExp_succ A hA i m]
    have htail:=gaussian_top_extra_zero A (A *ᵥ basisV i) (m+1) (by omega)
    calc
      _ = -(ExteriorAlgebra.ι ℂ (A *ᵥ basisV i)*gaussianExp A m+((m+1).factorial:ℂ)⁻¹ •
          (ExteriorAlgebra.ι ℂ (A *ᵥ basisV i)*gaussianQ A^(m+1))) := by simp only [htail,smul_zero,add_zero]
      _ = _ := by rw [gaussianExp_succ A m]; simp only [mul_add,mul_smul_comm]
def gaussianIntegral {m:ℕ} (A:Matrix (Fin (2*m)) (Fin (2*m)) ℂ):Ext (2*m)→ₗ[ℂ]ℂ :=
    (berezin (2*m)).comp (LinearMap.mulRight ℂ (gaussianExp A m))
theorem gaussian_integral_ward {m:ℕ} (A:Matrix (Fin (2*m)) (Fin (2*m)) ℂ)
    (hA:Aᵀ= -A) (i:Fin (2*m)) (x:Ext (2*m)):
    gaussianIntegral A (annihilation (LinearMap.proj i) x)=
      gaussianIntegral A (creation (A *ᵥ basisV i) x) := by
  have hh:=berezin_annihilation_zero (2*m) (LinearMap.proj i) (x*gaussianExp A m)
  rw [annihilation_apply,contract_product] at hh
  change berezin _ (annihilation (LinearMap.proj i) x*gaussianExp A m+
      involute x*annihilation (LinearMap.proj i) (gaussianExp A m))=0 at hh
  rw [ann_gaussianExp_full m A hA i,mul_neg,←mul_assoc,graded_commute_generator,map_add,map_neg] at hh
  change berezin _ (annihilation (LinearMap.proj i) x*gaussianExp A m) -
      berezin _ (ExteriorAlgebra.ι ℂ (A *ᵥ basisV i)*x*gaussianExp A m)=0 at hh
  exact sub_eq_zero.mp hh
#print axioms gaussianExp_zero
#print axioms gaussianExp_succ
#print axioms ann_gaussianExp_succ
#print axioms gaussian_top_extra_zero
#print axioms ann_gaussianExp_full
#print axioms gaussian_integral_ward
end
end XuGap.ActualU2GaussianExpWard
