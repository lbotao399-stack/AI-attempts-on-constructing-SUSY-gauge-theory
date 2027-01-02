import ActualPortGrassmannTop432
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
/-! Nondegenerate finite Berezin pairing for the literal native top
functional and actual ordered exterior basis. -/
namespace Paper
open YM YM.CF Matrix Finset Module
noncomputable section
set_option maxHeartbeats 850000
set_option quotPrecheck false
variable {n:Type*}[Fintype n][LinearOrder n]
local notation "e" => (Pi.basisFun ℂ n).ExteriorAlgebra
theorem actualPortBerezinBasisZero432(s:Finset n)(hs:s≠univ):
    actualPortBerezinLight432 (e s)=0:=by
  rw [ExteriorAlgebra.basis_apply_ofCard (Pi.basisFun ℂ n) rfl]
  change actualPortBerezinLight432 (ExteriorAlgebra.ιMulti ℂ s.card
    ((Pi.basisFun ℂ n) ∘ Set.powersetCard.ofFinEmbEquiv.symm (⟨s,rfl⟩:Set.powersetCard n s.card)))=0
  unfold actualPortBerezinLight432
  have hc:Fintype.card n≠s.card:=by
    intro h
    exact hs (Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by rw [Finset.card_univ,h]))
  rw [ExteriorAlgebra.liftAlternating_apply_ιMulti,dif_neg hc]
  rfl
theorem actualPortBerezinBasisTop432:
    actualPortBerezinLight432 (e (univ:Finset n))≠0:=by
  rw [ExteriorAlgebra.basis_apply_ofCard (Pi.basisFun ℂ n) rfl]
  have h:(univ:Finset n).card=Fintype.card n:=Finset.card_univ
  let p:=Set.powersetCard.ofFinEmbEquiv.symm (⟨univ,rfl⟩:Set.powersetCard n (univ:Finset n).card)
  let a:Fin (univ:Finset n).card≃n:=Equiv.ofBijective p ((Fintype.bijective_iff_injective_and_card p).mpr ⟨p.injective,by rw [Fintype.card_fin,Finset.card_univ]⟩)
  change actualPortBerezinLight432 (ExteriorAlgebra.ιMulti ℂ (univ:Finset n).card ((Pi.basisFun ℂ n) ∘ p))≠0
  have hv:(Pi.basisFun ℂ n) ∘ p=((Pi.basisFun ℂ n).reindex a.symm : Fin (univ:Finset n).card→n→ℂ):=by funext i; simp only [Function.comp_apply,Module.Basis.reindex_apply,Equiv.symm_symm];rfl
  rw [hv]
  unfold actualPortBerezinLight432
  rw [ExteriorAlgebra.liftAlternating_apply_ιMulti,dif_pos h.symm,←Module.Basis.det_reindex']
  exact (Module.Basis.isUnit_det _ _).ne_zero
theorem actualPortBerezinBasisPair432(s t:Finset n):
    actualPortBerezinLight432 (e s*e t)=0 ↔ t≠sᶜ:=by
  let s':Set.powersetCard n s.card:=⟨s,rfl⟩
  let t':Set.powersetCard n t.card:=⟨t,rfl⟩
  by_cases hd:Disjoint s t
  · rw [ExteriorAlgebra.basis_mul_of_disjoint (Pi.basisFun ℂ n) s' t' hd,Units.smul_def,map_zsmul]
    change (_:ℤ) • actualPortBerezinLight432 (e (s.disjUnion t hd))=0 ↔ _
    have hsg:((Set.powersetCard.permOfDisjoint (s:=s') (t:=t') hd).sign:ℤ)≠0:=Units.ne_zero _
    rw [←Int.cast_smul_eq_zsmul ℂ]
    have hsc:(((Set.powersetCard.permOfDisjoint (s:=s') (t:=t') hd).sign:ℤ):ℂ)≠0:=by exact_mod_cast hsg
    have hdis:s.disjUnion t hd=univ↔t=sᶜ:=by
      rw [Finset.disjUnion_eq_union]
      constructor
      · intro hu
        ext i
        simp only [Finset.mem_compl]
        constructor
        · intro ht hs;exact Finset.disjoint_left.mp hd hs ht
        · intro hs
          have h:i∈s∪t:=by rw [hu];exact Finset.mem_univ _
          exact (Finset.mem_union.mp h).resolve_left hs
      · intro h;rw [h,Finset.union_compl]
    by_cases h:t=sᶜ
    · have hh:=hdis.mpr h
      rw [hh]
      simp [h,hsc,actualPortBerezinBasisTop432]
    · have hh: s.disjUnion t hd≠univ:=fun z=>h (hdis.mp z)
      have hu:s∪t≠univ:=by simpa only [Finset.disjUnion_eq_union] using hh
      simp [h,actualPortBerezinBasisZero432 _ hu]
  · rw [ExteriorAlgebra.basis_mul_of_not_disjoint (Pi.basisFun ℂ n) s' t' hd,map_zero]
    have h:t≠sᶜ:=by intro he;exact hd (he ▸ disjoint_compl_right)
    simp [h]
theorem actualPortBerezinPerfect432(O:actualPortGrass432 n)
    (h:∀Q:actualPortGrass432 n,actualPortBerezinLight432 (Q*O)=0):O=0:=by
  apply (e).repr.injective
  ext s
  have he:=h (e sᶜ)
  have hr:O=∑t:Finset n,((e).repr O t) • e t:=((e).sum_repr O).symm
  rw [hr,Finset.mul_sum,map_sum] at he
  simp only [mul_smul_comm,map_smul,smul_eq_mul] at he
  rw [Finset.sum_eq_single s] at he
  · have hn:actualPortBerezinLight432 (e sᶜ*e s)≠0:=by
      simp [actualPortBerezinBasisPair432]
    simpa using (mul_eq_zero.mp he).resolve_right hn
  · intro t ht hts
    rw [(actualPortBerezinBasisPair432 _ _).mpr (by simpa using hts),mul_zero]
  · simp
end
end Paper

#print axioms Paper.actualPortBerezinBasisZero432
#print axioms Paper.actualPortBerezinBasisTop432
#print axioms Paper.actualPortBerezinBasisPair432
#print axioms Paper.actualPortBerezinPerfect432
