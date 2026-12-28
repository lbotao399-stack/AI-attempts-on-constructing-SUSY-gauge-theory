import XuGap.ActualU2ChargeOrientation
namespace XuGap.ActualU2PairPfExact
noncomputable section
open scoped Matrix BigOperators
open Equiv Equiv.Perm ActualFiniteSU2OverlapU01 ActualU2PairPfStandard ActualU2PfaffianCongruence ActualU2VacuumSign ActualU2ChargeOrientation
variable {r:ℕ}
abbrev PairPerm (r:ℕ) := {π:Equiv.Perm (PairIndex r) // ∀ j:Fin r,(π (j,0)).1=(π (j,1)).1}
def pairPermEquiv (r:ℕ) : (Equiv.Perm (Fin r) × (Fin r→Equiv.Perm (Fin 2))) ≃ PairPerm r :=
  Equiv.ofBijective (fun p=>⟨prodCongrLeft (fun _:Fin 2=>p.1)*prodCongrRight p.2,fun j=>rfl⟩) (by
    constructor
    · intro p q h
      have hh:=congrArg Subtype.val h
      have ha : p.1=q.1 := by
        apply Equiv.ext
        intro j
        exact congrArg Prod.fst (congrArg (fun π:Equiv.Perm (PairIndex r)=>π (j,0)) hh)
      have hb : p.2=q.2 := by
        funext j
        apply Equiv.ext
        intro k
        exact congrArg Prod.snd (congrArg (fun π:Equiv.Perm (PairIndex r)=>π (j,k)) hh)
      exact Prod.ext ha hb
    · intro p
      obtain ⟨σ,τ,h⟩:=pair_perm_factor p.val p.property
      exact ⟨(σ,τ),Subtype.ext h.symm⟩)
theorem pairPerm_card : Fintype.card (PairPerm r)=r.factorial*2^r := by
  rw [←Fintype.card_congr (pairPermEquiv r),Fintype.card_prod,Fintype.card_perm,Fintype.card_fin,Fintype.card_fun,Fintype.card_perm,Fintype.card_fin,Fintype.card_fin]
  norm_num
theorem standard_pf_exact (b:Fin r→ℂ) :
    pfaffianOrdered (r*2) (Matrix.reindex finProdFinEquiv finProdFinEquiv (pairMatrix b))=∏ j,b j := by
  classical
  rw [actual_pf_alternating,pairedAlternating_apply]
  simp only [Pi.basisFun_apply,Matrix.toBilin'_single]
  let e : PairIndex r ≃ Fin (r*2) := finProdFinEquiv
  let term (π:Equiv.Perm (Fin (r*2))) : ℂ := ((sign π:ℤ):ℂ)*
    ∏ j : Fin r, (Matrix.reindex finProdFinEquiv finProdFinEquiv (pairMatrix b)) (π (e (j,0))) (π (e (j,1)))
  change ((2:ℂ)^r*(Nat.factorial r:ℂ))⁻¹*(∑ π,term π)=_
  have hsum : (∑ π:Equiv.Perm (Fin (r*2)),term π) =
      ∑ π:Equiv.Perm (PairIndex r), if (∀ j:Fin r,(π (j,0)).1=(π (j,1)).1) then ∏ j,b j else 0 := by
    apply Fintype.sum_equiv (e.symm.permCongr)
    intro π
    let τ : Equiv.Perm (PairIndex r) := e.symm.permCongr π
    have hs : sign τ=sign π := sign_permCongr e.symm π
    have he : term π=((sign τ:ℤ):ℂ)* ∏ j,pairMatrix b (τ (j,0)) (τ (j,1)) := by
      unfold term τ
      rw [hs]
      congr 1
    exact he.trans (pair_term b τ)
  rw [hsum,←Finset.sum_filter]
  rw [Finset.sum_const,←Fintype.card_ofFinset]
  change ((2:ℂ)^r*(Nat.factorial r:ℂ))⁻¹*(Fintype.card (PairPerm r) • ∏ j,b j)=_
  rw [pairPerm_card,nsmul_eq_mul]
  push_cast
  have hn : (r.factorial:ℂ)≠0 := by exact_mod_cast Nat.factorial_ne_zero r
  have h2:(2:ℂ)^r≠0 := pow_ne_zero _ (by norm_num)
  field_simp [hn,h2]
  ring
#print axioms pairPermEquiv
#print axioms pairPerm_card
#print axioms standard_pf_exact
end
end XuGap.ActualU2PairPfExact
