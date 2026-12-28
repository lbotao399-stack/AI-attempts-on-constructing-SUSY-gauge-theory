import XuGap.ActualNativeComplexAliasSum
import XuGap.NativeActualSmoothBand947
namespace XuGap.ActualNativeComplexPeriod
noncomputable section
open Complex
open scoped BigOperators
open XuGap.ActualNativeComplexAlias XuGap.ActualNativeComplexAliasSum
open XuGap.ActualNativeComplexWilson XuGap.ActualNativeComplexCone
open XuGap.NativeActualSmoothBand947 XuGap.NativeSmoothBandRealDenom947

theorem dirichlet_periodic (k:ℕ) (z:ℂ) (n:ℤ):
    complexDirichletBox k (z+(n:ℂ)*(2*(Real.pi:ℂ)))=complexDirichletBox k z:=by
  unfold complexDirichletBox
  congr 1
  congr 1
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  have he:((j:ℂ)+1)*(z+(n:ℂ)*(2*(Real.pi:ℂ))) =
      ((j:ℂ)+1)*z+(((j:ℤ)+1)*n:ℤ)*(2*(Real.pi:ℂ)):=by push_cast;ring
  rw [he,Complex.cos_add_int_mul_two_pi]

theorem complexBox_periodic (k:ℕ) (q:Fin 4→ℂ) (n:Fin 4→ℤ):
    complexBox k (fun i=>q i+(n i:ℂ)*(2*(Real.pi:ℂ)))=complexBox k q:=by
  unfold complexBox
  apply Finset.prod_congr rfl
  intro i _
  exact dirichlet_periodic k (q i) (n i)

theorem complexQ_periodic (q:Fin 4→ℂ) (n:Fin 4→ℤ):
    complexQ (fun i=>q i+(n i:ℂ)*(2*(Real.pi:ℂ)))=complexQ q:=by
  unfold complexQ complexW
  simp_rw [Complex.cos_add_int_mul_two_pi,Complex.sin_add_int_mul_two_pi]

theorem complexW_periodic (q:Fin 4→ℂ) (n:Fin 4→ℤ):
    complexW (fun i=>q i+(n i:ℂ)*(2*(Real.pi:ℂ)))=complexW q:=by
  unfold complexW
  simp_rw [Complex.cos_add_int_mul_two_pi]

theorem denom_periodic (q:Fin 4→ℂ) (n:Fin 4→ℤ):
    denom (fun i=>q i+(n i:ℂ)*(2*(Real.pi:ℂ)))=denom q:=by
  unfold denom complexOmega
  rw [complexQ_periodic,complexW_periodic]

def nextAlias (k:ℕ) (i:Fin 4) (r:Alias):Alias:=
  Function.update r i (if r i=(k:ℤ) then -(k:ℤ) else r i+1)
def prevAlias (k:ℕ) (i:Fin 4) (r:Alias):Alias:=
  Function.update r i (if r i=-(k:ℤ) then (k:ℤ) else r i-1)

theorem nextAlias_mem (k:ℕ) (i:Fin 4) (r:Alias) (hr:r∈centeredAliases k):
    nextAlias k i r∈centeredAliases k:=by
  rw [centeredAliases,Fintype.mem_piFinset] at *
  intro j
  have hh:=hr j
  rw [Finset.mem_Icc] at *
  by_cases hj:j=i
  · subst j
    unfold nextAlias
    rw [Function.update_self]
    split <;> omega
  · simpa [nextAlias,Function.update_of_ne hj] using hh

theorem prev_nextAlias (k:ℕ) (i:Fin 4) (r:Alias) (hr:r∈centeredAliases k):
    prevAlias k i (nextAlias k i r)=r:=by
  rw [centeredAliases,Fintype.mem_piFinset] at hr
  have hri:=hr i
  rw [Finset.mem_Icc] at hri
  funext j
  by_cases hj:j=i
  · subst j
    unfold prevAlias nextAlias
    simp only [Function.update_self]
    split <;> split <;> omega
  · simp [prevAlias,nextAlias,Function.update_of_ne hj]

theorem nextAlias_inj (k:ℕ) (i:Fin 4) (r s:Alias)
    (hr:r∈centeredAliases k) (hs:s∈centeredAliases k)
    (he:nextAlias k i r=nextAlias k i s):r=s:=by
  rw [←prev_nextAlias k i r hr,←prev_nextAlias k i s hs,he]

theorem nextAlias_image (k:ℕ) (i:Fin 4):
    (centeredAliases k).image (nextAlias k i)=centeredAliases k:=by
  apply Finset.eq_of_subset_of_card_le
  · intro r hr
    obtain ⟨s,hs,rfl⟩:=Finset.mem_image.mp hr
    exact nextAlias_mem k i s hs
  · rw [Finset.card_image_of_injOn]
    intro r hr s hs he
    exact nextAlias_inj k i r s hr hs he

/-- Exact boundary alias permutation: the discarded extreme alias wraps by
one full fine-zone period, not by an approximate real derivative. -/
theorem alias_shift (k:ℕ) (i:Fin 4) (r:Alias) (p:Fin 4→ℂ):
    complexAliasArg (2*k+1) (Function.update p i (p i+2*(Real.pi:ℂ))) r =
      fun j=>complexAliasArg (2*k+1) p (nextAlias k i r) j+
        ((if j=i ∧ r i=(k:ℤ) then 1 else 0:ℤ):ℂ)*(2*(Real.pi:ℂ)):=by
  funext j
  have hm:((2*k+1:ℕ):ℂ)≠0:=by exact_mod_cast (show 2*k+1≠0 by omega)
  by_cases hj:j=i
  · subst j
    by_cases hr:r i=(k:ℤ)
    · simp [complexAliasArg,nextAlias,hr]
      have hm':(2*(k:ℂ)+1)≠0:=by simpa using hm
      field_simp [hm']
      ring
    · simp [complexAliasArg,nextAlias,hr]
      ring_nf
  · simp [complexAliasArg,nextAlias,Function.update_of_ne hj,hj]

#print axioms XuGap.ActualNativeComplexPeriod.dirichlet_periodic
#print axioms XuGap.ActualNativeComplexPeriod.complexBox_periodic
#print axioms XuGap.ActualNativeComplexPeriod.complexQ_periodic
#print axioms XuGap.ActualNativeComplexPeriod.complexW_periodic
#print axioms XuGap.ActualNativeComplexPeriod.denom_periodic
#print axioms XuGap.ActualNativeComplexPeriod.nextAlias_mem
#print axioms XuGap.ActualNativeComplexPeriod.prev_nextAlias
#print axioms XuGap.ActualNativeComplexPeriod.nextAlias_inj
#print axioms XuGap.ActualNativeComplexPeriod.nextAlias_image
#print axioms XuGap.ActualNativeComplexPeriod.alias_shift
end
end XuGap.ActualNativeComplexPeriod
