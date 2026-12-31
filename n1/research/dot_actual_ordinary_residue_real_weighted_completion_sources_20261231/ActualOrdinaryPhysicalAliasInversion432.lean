import ActualOrdinaryPhysicalAliasOrthogonality432

/-! Exact inverse of the actual centered fine-residue phase
matrix. Complex p is permitted; the common p phase cancels only
in the alias-to-alias orthogonality. The dual residue sum has an
explicit common phase and is not simply real unitarity. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators

theorem actualAliasPhysicalDualPhasePair432 (L:ℕ)(p:HistMomentum)
    (l r s:HistAlias L):
    actualAliasPhysicalPhase432 L p l r*(actualAliasPhysicalPhase432 L p l s)⁻¹=
      Complex.exp (Complex.I*∑i:Fin 4,p i*((r i).val-(s i).val:ℂ)/(L:ℂ))*
        ∏i:Fin 4,actualAliasSlotPhase432 L (r i) (s i) (l i):=by
  unfold actualAliasPhysicalPhase432 actualAliasSlotPhase432
  rw [←Complex.exp_neg,←Complex.exp_add,←Complex.exp_sum,←Complex.exp_add]
  congr 1
  simp only [Finset.mul_sum,←Finset.sum_neg_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold histAliasMomentum
  ring

theorem actualAliasPhysicalDualOrthogonality432 (L:ℕ)(hL:0<L)(p:HistMomentum)
    (r s:HistAlias L):
    (∑l:HistAlias L,actualAliasPhysicalPhase432 L p l r*
      (actualAliasPhysicalPhase432 L p l s)⁻¹)=
      if r=s then (L:ℂ)^4 else 0:=by
  classical
  simp_rw [actualAliasPhysicalDualPhasePair432,←Finset.mul_sum]
  rw [←Fintype.piFinset_univ,Finset.sum_prod_piFinset]
  simp_rw [actualAliasSlotPhaseSum432 L hL]
  by_cases h:r=s
  · subst s; simp
  · rw [if_neg h]
    have h':∃i,r i≠s i:=by
      by_contra hn
      push_neg at hn
      exact h (funext hn)
    obtain ⟨i,hi⟩:=h'
    have hzero:(∏i:Fin 4,if r i=s i then (L:ℂ) else 0)=0:=by
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [hi]
    rw [hzero,mul_zero]

def actualPhysicalResidueSynthesis432 (L:ℕ)(p:HistMomentum)(a:HistAlias L→ℂ):
    HistAlias L→ℂ:=fun r=>∑l:HistAlias L,actualAliasPhysicalPhase432 L p l r*a l

def actualPhysicalResidueAnalysis432 (L:ℕ)(p:HistMomentum)(w:HistAlias L→ℂ):
    HistAlias L→ℂ:=fun l=>(1/(L:ℂ)^4)*
      ∑r:HistAlias L,(actualAliasPhysicalPhase432 L p l r)⁻¹*w r

theorem actualPhysicalResidueAnalysisSynthesis432 (L:ℕ)(hL:0<L)(p:HistMomentum)
    (a:HistAlias L→ℂ):actualPhysicalResidueAnalysis432 L p
      (actualPhysicalResidueSynthesis432 L p a)=a:=by
  classical
  funext l
  unfold actualPhysicalResidueAnalysis432 actualPhysicalResidueSynthesis432
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [←mul_assoc,←Finset.sum_mul]
  have hsum(b:HistAlias L):
      (∑r:HistAlias L,(actualAliasPhysicalPhase432 L p l r)⁻¹*
        actualAliasPhysicalPhase432 L p b r)=if b=l then (L:ℂ)^4 else 0:=by
    simpa [mul_comm] using actualAliasPhysicalOrthogonality432 L hL p b l
  simp_rw [hsum,ite_mul,zero_mul]
  have hLc:(L:ℂ)≠0:=by exact_mod_cast hL.ne'
  simp [hLc]

theorem actualPhysicalResidueSynthesisAnalysis432 (L:ℕ)(hL:0<L)(p:HistMomentum)
    (w:HistAlias L→ℂ):actualPhysicalResidueSynthesis432 L p
      (actualPhysicalResidueAnalysis432 L p w)=w:=by
  classical
  funext r
  unfold actualPhysicalResidueAnalysis432 actualPhysicalResidueSynthesis432
  simp_rw [mul_left_comm _ (1/(L:ℂ)^4),←Finset.mul_sum,Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [←mul_assoc,←Finset.sum_mul,actualAliasPhysicalDualOrthogonality432 L hL p]
  have hLc:(L:ℂ)≠0:=by exact_mod_cast hL.ne'
  simp [ite_mul,hLc,eq_comm]

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualPhysicalResidueSynthesisAnalysis432
