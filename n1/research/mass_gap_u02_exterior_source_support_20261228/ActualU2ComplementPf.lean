import XuGap.ActualU2OrderedSourceCongruence
import Mathlib.GroupTheory.Perm.Finite
namespace XuGap.ActualU2ComplementPf
noncomputable section
open scoped Matrix BigOperators
open Equiv Equiv.Perm ActualFiniteSU2OverlapU01 ActualU2PfaffianCongruence ActualU2OrderedSourceCongruence
variable {k r:ℕ}
abbrev Nslots (k r:ℕ):=k+r*2
def splitSlots (k r:ℕ): Fin k ⊕ Fin (r*2) ≃ Fin (Nslots k r):=finSumFinEquiv
def prefixRows (k r:ℕ) : Fin k→Fin (Nslots k r)→ℂ := fun j=>Pi.single (splitSlots k r (.inl j)) 1
def tailMatrix (A:Matrix (Fin (Nslots k r)) (Fin (Nslots k r)) ℂ) : Matrix (Fin (r*2)) (Fin (r*2)) ℂ :=
    A.submatrix (fun j=>splitSlots k r (.inr j)) (fun j=>splitSlots k r (.inr j))
abbrev FixPrefix (k r:ℕ):={π:Equiv.Perm (Fin k⊕Fin (r*2)) // ∀ j,π (.inl j)=.inl j}
def tailPermutation (k r:ℕ) : Equiv.Perm (Fin (r*2)) ≃ FixPrefix k r :=
  Equiv.ofBijective (fun π=>⟨Equiv.sumCongr (Equiv.refl (Fin k)) π,fun j=>rfl⟩) (by
    constructor
    · intro p q h
      apply Equiv.ext
      intro j
      have hh:=congrArg (fun x:FixPrefix k r=>x.val (.inr j)) h
      exact Sum.inr.inj hh
    · intro p
      have hp : Set.MapsTo p.val (Set.range (Sum.inl:Fin k→Fin k⊕Fin (r*2))) (Set.range Sum.inl) := by
        rintro _ ⟨j,rfl⟩
        rw [p.property j]
        exact ⟨j,rfl⟩
      have hm:=mem_sumCongrHom_range_of_perm_mapsTo_inl hp
      obtain ⟨⟨σ,τ⟩,h⟩:=hm
      have hs : σ=Equiv.refl _ := by
        apply Equiv.ext
        intro j
        have hh:=congrArg (fun π:Equiv.Perm (Fin k⊕Fin (r*2))=>π (.inl j)) h
        change Sum.inl (σ j)=p.val (.inl j) at hh
        rw [p.property] at hh
        exact Sum.inl.inj hh
      subst σ
      exact ⟨τ,Subtype.ext h⟩)
theorem prefix_word_complement_pf (k r:ℕ) (A:Matrix (Fin (Nslots k r)) (Fin (Nslots k r)) ℂ) :
    orderedWord (Nslots k r) k A (prefixRows k r)=pfaffianOrdered (r*2) (tailMatrix A) := by
  rw [orderedWord_alternating,wordAlternating_apply,actual_pf_alternating,pairedAlternating_apply]
  simp only [Pi.basisFun_apply,rowLin_single,Matrix.toBilin'_single]
  let e:=splitSlots k r
  let term (π:Equiv.Perm (Fin (Nslots k r))) : ℂ := ((sign π:ℤ):ℂ)*
    ((∏ j:Fin k,prefixRows k r j (π (wordSlots k r (.inl j))))*
      ∏ j:Fin r,A (π (wordSlots k r (.inr (j,0)))) (π (wordSlots k r (.inr (j,1)))))
  let v (π:Equiv.Perm (Fin k⊕Fin (r*2))) : ℂ := term (e.permCongr π)
  have hsum : (∑ π:Equiv.Perm (Fin (Nslots k r)),term π)=∑ π:Equiv.Perm (Fin k⊕Fin (r*2)),v π :=
    Fintype.sum_equiv (e.symm.permCongr) _ _ (fun π=>by change term π = term (e.permCongr (e.symm.permCongr π)); rw [←Equiv.permCongr_symm,e.permCongr.apply_symm_apply])
  change ((2:ℂ)^r*(Nat.factorial r:ℂ))⁻¹*(∑ π,term π)=_
  rw [hsum]
  congr 1
  have hv (π:Equiv.Perm (Fin k⊕Fin (r*2))) (h:¬∀ j,π (.inl j)=.inl j) : v π=0 := by
    push_neg at h
    obtain ⟨j,hj⟩:=h
    unfold v term
    have hz : prefixRows k r j ((e.permCongr π) (wordSlots k r (.inl j)))=0 := by
      rw [show wordSlots k r (.inl j)=e (.inl j) from rfl,permCongr_apply,e.symm_apply_apply]
      change Pi.single (e (.inl j)) 1 (e (π (.inl j)))=_
      simp [Pi.single_apply,e.injective.ne hj,eq_comm]
    rw [Finset.prod_eq_zero (Finset.mem_univ j) hz,zero_mul,mul_zero]
  calc
    _ = ∑ π ∈ Finset.univ.filter (fun π:Equiv.Perm (Fin k⊕Fin (r*2))=>∀ j,π (.inl j)=.inl j),v π := by
      symm; apply Finset.sum_subset (Finset.filter_subset _ _)
      intro π _ h
      exact hv π (by simpa using h)
    _ = ∑ π:FixPrefix k r,v π.val := by exact Finset.sum_subtype _ (by simp) _
    _ = _ := by
      apply Fintype.sum_equiv (tailPermutation k r).symm
      intro π
      obtain ⟨τ,rfl⟩:=(tailPermutation k r).surjective π
      rw [Equiv.symm_apply_apply]
      unfold v term
      have hs : sign (e.permCongr (tailPermutation k r τ).val)=sign τ := by
        rw [sign_permCongr]
        change sign (Equiv.sumCongr (Equiv.refl (Fin k)) τ)=_
        rw [sign_sumCongr,sign_refl,one_mul]
      rw [hs]
      have hp : (∏ j:Fin k,prefixRows k r j ((e.permCongr (tailPermutation k r τ).val) (wordSlots k r (.inl j))))=1 := by
        apply Finset.prod_eq_one
        intro j _
        rw [show wordSlots k r (.inl j)=e (.inl j) from rfl,permCongr_apply,e.symm_apply_apply]
        change Pi.single (e (.inl j)) 1 (e (.inl j))=1
        simp
      rw [hp,one_mul]
      congr 1
      apply Finset.prod_congr rfl
      intro j _
      rw [show wordSlots k r (.inr (j,0))=e (.inr (finProdFinEquiv (j,0))) from rfl,
        show wordSlots k r (.inr (j,1))=e (.inr (finProdFinEquiv (j,1))) from rfl]
      simp only [permCongr_apply,e.symm_apply_apply]
      rfl
#print axioms tailPermutation
#print axioms prefix_word_complement_pf
end
end XuGap.ActualU2ComplementPf
