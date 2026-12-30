"""Extract only historical finite coefficient proof slices, no occupied port."""
from pathlib import Path
import subprocess
here=Path(__file__).resolve().parent
repo=here/'../../candidate'
main='79291abedfb9487f0611b92140a3ba7b2ec7365b'
tree=subprocess.check_output(['git','-C',str(repo),'ls-tree','-r','--name-only',main],text=True).splitlines()
def get(m):
 p=next(p for p in tree if p.endswith('/'+m+'.lean'))
 return subprocess.check_output(['git','-C',str(repo),'show',f'{main}:{p}'],text=True)
def cut(m,start,stop):
 s=get(m);return s[s.index(start):s.index(stop)]
s='''import ActualBerezinOrientation
import Mathlib.LinearAlgebra.ExteriorAlgebra.OfAlternating

/-! Narrow port of the original U02 finite ordered Gaussian coefficient
proof. The archived proof slices are from the original 4.19 project at
main 79291abed; see PORT_SCOPE.md. No old Ward or Fock machinery is imported
or claimed ported. -/
namespace Step17Source.Occupied.Flat
noncomputable section
open scoped Matrix BigOperators
open XuGap.ActualFiniteSU2OverlapU01
abbrev Vec (N:ℕ):=Fin N→ℂ
'''
s+=cut('ActualU2OrderedSourceCongruence','def wordSlots','def wordAlternating')
s+='''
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

'''
s+=cut('ActualU2ExteriorBerezin','abbrev Ext','#print axioms berezin_top').replace('  rw [orderedWord_alternating,wordAlternating_apply]\n  simp only [exteriorExpandedGaussian,map_smul,map_sum,Pi.basisFun_apply,rowLin_single,Matrix.toBilin\'_single,smul_eq_mul]','  rw [orderedWord_sum]\n  simp only [exteriorExpandedGaussian,map_smul,map_sum,smul_eq_mul]')
s+=cut('ActualU2ExteriorGaussianExpansion','def basisV','#print axioms basisV_expand')
s+=cut('ActualU2GaussianProductRead','def choiceEquiv','#print axioms choiceEquiv')
s+=cut('ActualU2SourceRank','theorem source_word_invalid','theorem orderedWord_all_rank_congr')
s+='''
def gaussianQ {N:ℕ} (A:Matrix (Fin N) (Fin N) ℂ):Ext N := (1/2:ℂ) • quadraticSum A
'''
s+=cut('ActualU2GaussianExpWard','def gaussianExp','theorem gaussianExp_zero')
s+=cut('ActualU2GaussianIntegralRead','def gaussianIntegralAt','theorem gaussian_integral_top')
s+='''
theorem gaussian_read_full {N k : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (f : Fin k → Vec N) :
    gaussianIntegralAt A N (ExteriorAlgebra.ιMulti ℂ k f) = orderedWord N k A f := by
  by_cases h:k≤N ∧ (N-k)%2=0
  · obtain ⟨r,hr⟩ : ∃ r:ℕ,N=k+r*2 := ⟨(N-k)/2,by omega⟩
    subst N
    exact gaussian_read_valid k r _ (by omega) A f
  · exact gaussian_read_invalid A f h

end
end Step17Source.Occupied.Flat

'''
for th in ['orderedWord_sum','berezin_top','berezin_other_degree','exterior_concat','berezin_basis_perm','berezin_basis_noninjective','berezin_expansion_agrees','basisV_expand','exterior_wedge_expand','pair_flatten','quadratic_power_expand','choiceEquiv','expanded_gaussian_is_product','ordered_word_gaussian_product','source_word_invalid','gaussian_read_other_degree','gaussian_read_valid','gaussian_read_invalid','gaussian_read_full']:
 s+=f'#print axioms Step17Source.Occupied.Flat.{th}\n'
(here/'diagnostics/FlatGaussianOrdered.initial.lean.txt').write_text(s)
