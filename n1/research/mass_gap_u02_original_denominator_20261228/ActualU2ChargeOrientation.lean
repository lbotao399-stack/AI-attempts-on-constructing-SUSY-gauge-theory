import XuGap.ActualU2PairPfStandard
import XuGap.ActualU2VacuumSign
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Tactic.FinCases
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 3000000
namespace XuGap.ActualU2ChargeOrientation
noncomputable section
open scoped Matrix BigOperators
open Equiv Equiv.Perm ActualFiniteSU2OverlapU01 ActualU2PairPfStandard ActualU2PfaffianCongruence ActualU2VacuumSign

/-- Pair-major read: (chirality/color, pair spin) to the actual spin/color slot. -/
def pairSlot : Fin 6 × Fin 2 ≃ Fin 4 × Fin 3 :=
  (Equiv.prodCongr ((finProdFinEquiv (m:=2) (n:=3)).symm : Fin 6 ≃ Fin 2×Fin 3) (Equiv.refl _)).trans
    ((Equiv.prodAssoc (Fin 2) (Fin 3) (Fin 2)).trans
      ((Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm (Fin 3) (Fin 2))).trans
        ((Equiv.prodAssoc (Fin 2) (Fin 2) (Fin 3)).symm.trans
          (Equiv.prodCongr (finProdFinEquiv (m:=2) (n:=2)) (Equiv.refl _)))))

def localPairPerm : Equiv.Perm (Fin 12) :=
  ((finProdFinEquiv (m:=6) (n:=2)).symm : Fin 12 ≃ Fin 6 × Fin 2).trans (pairSlot.trans (finProdFinEquiv (m:=4) (n:=3)))

theorem localPairPerm_explicit : localPairPerm =
    (Equiv.swap 1 2 * Equiv.swap 1 4 * Equiv.swap 1 3) *
    (Equiv.swap 7 8 * Equiv.swap 7 10 * Equiv.swap 7 9) := by
  ext i
  fin_cases i <;> decide

theorem localPairPerm_even : sign localPairPerm=1 := by
  rw [localPairPerm_explicit]
  simp only [map_mul,sign_swap (by decide : (1:Fin 12)≠2),sign_swap (by decide : (1:Fin 12)≠4),
    sign_swap (by decide : (1:Fin 12)≠3),sign_swap (by decide : (7:Fin 12)≠8),
    sign_swap (by decide : (7:Fin 12)≠10),sign_swap (by decide : (7:Fin 12)≠9)]
  simp

def localPairWeight (c:Fin 6) : ℂ := if c.val<3 then -1 else 1

theorem localPairWeight_prod : (∏ c:Fin 6, localPairWeight c)= -1 := by
  simp [Fin.prod_univ_succ,localPairWeight]

theorem chargeSpin_literal : chargeSpin=!![(0:ℂ),-1,0,0;1,0,0,0;0,0,0,1;0,0,-1,0] := by
  ext a b
  fin_cases a <;> fin_cases b <;> norm_num [chargeSpin,spinJ,gradingSpin,Matrix.mul_apply,Fin.sum_univ_four] <;>
    simp only [show (2:Fin 4)=Fin.succ (Fin.succ 0) from rfl,
      show (3:Fin 4)=Fin.succ (Fin.succ (Fin.succ 0)) from rfl,
      show (2:Fin 3)=Fin.succ (Fin.succ 0) from rfl,Matrix.cons_val_succ,Matrix.cons_val_zero] <;> norm_num

theorem localCharge_pair_matrix (c d:Fin 6) (k l:Fin 2) :
    (if (pairSlot (c,k)).2=(pairSlot (d,l)).2 then chargeSpin (pairSlot (c,k)).1 (pairSlot (d,l)).1 else 0)=
      pairMatrix localPairWeight (c,k) (d,l) := by
  rw [chargeSpin_literal]
  fin_cases c <;> fin_cases d <;> fin_cases k <;> fin_cases l <;>
    norm_num [pairSlot,finProdFinEquiv,Equiv.prodAssoc,Equiv.prodComm,pairMatrix,localPairWeight] <;> (first | rfl | decide)

abbrev Vcount (n:ℕ) := n*(n*(n*n))
abbrev pairCount (n:ℕ) := Vcount n*6

theorem pairCount_twice (n:ℕ) : pairCount n*2=slotCount n := by
  unfold pairCount Vcount slotCount
  ring

def pairCanonical (n:ℕ) : PairIndex (pairCount n) ≃ Fin (slotCount n) :=
  (finProdFinEquiv (m:=pairCount n) (n:=2)).trans (finCongr (pairCount_twice n))

def pairToSlot (n:ℕ) : PairIndex (pairCount n) ≃ Slot n :=
  (Equiv.prodCongr (finProdFinEquiv (m:=Vcount n) (n:=6)).symm (Equiv.refl _)).trans
    ((Equiv.prodAssoc (Fin (Vcount n)) (Fin 6) (Fin 2)).trans
      (Equiv.prodCongr (siteOrder n).symm pairSlot))

def pairWeight (n:ℕ) (j:Fin (pairCount n)) : ℂ :=
  localPairWeight ((finProdFinEquiv (m:=Vcount n) (n:=6)).symm j).2

def chargePairPerm (n:ℕ) : Equiv.Perm (Fin (slotCount n)) :=
  (pairCanonical n).symm.trans ((pairToSlot n).trans (slotOrder n))

theorem chargePairPerm_block (n:ℕ) : chargePairPerm n =
    (finProdFinEquiv (m:=Vcount n) (n:=12)).permCongr (prodCongrRight (fun _ : Fin (Vcount n)=>localPairPerm)) := by
  apply Equiv.ext
  intro i
  obtain ⟨⟨j,k⟩,rfl⟩ := (pairCanonical n).surjective i
  obtain ⟨⟨s,c⟩,rfl⟩ := (finProdFinEquiv (m:=Vcount n) (n:=6)).surjective j
  have he : pairCanonical n (finProdFinEquiv (s,c),k) =
      finProdFinEquiv (m:=Vcount n) (n:=12) (s,finProdFinEquiv (c,k)) := by
    apply Fin.ext
    simp [pairCanonical,finProdFinEquiv]
    ring
  unfold chargePairPerm
  simp only [Equiv.trans_apply,Equiv.symm_apply_apply]
  rw [he]
  change slotOrder n (pairToSlot n (finProdFinEquiv (s,c),k)) = _
  simp [pairToSlot,slotOrder,localPairPerm,Equiv.permCongr_apply]
  change _ = (finProdFinEquiv (m:=Vcount n) (n:=12))
    ((prodCongrRight (fun _ : Fin (Vcount n)=>localPairPerm))
      ((finProdFinEquiv (m:=Vcount n) (n:=12)).symm (finProdFinEquiv (s,finProdFinEquiv (c,k)))))
  rw [Equiv.symm_apply_apply]
  simp [localPairPerm]
  rfl

theorem chargePairPerm_even (n:ℕ) : sign (chargePairPerm n)=1 := by
  rw [chargePairPerm_block]
  calc
    _ = sign (prodCongrRight (fun _ : Fin (Vcount n)=>localPairPerm)) := sign_permCongr _ _
    _ = _ := by rw [sign_prodCongrRight]; simp [localPairPerm_even]

theorem pairWeight_positive (g:Geometry) : 0<(∏ j,pairWeight g.n j).re := by
  have hh : (∏ j,pairWeight g.n j) = ∏ s:Fin (Vcount g.n), ∏ c:Fin 6, localPairWeight c := by
    calc
      _ = ∏ p : Fin (Vcount g.n)×Fin 6, localPairWeight p.2 :=
        Fintype.prod_equiv (finProdFinEquiv (m:=Vcount g.n) (n:=6)).symm _ _ (fun _=>rfl)
      _ = _ := Fintype.prod_prod_type _
  rw [hh]
  simp only [localPairWeight_prod,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  have he : Even (Vcount g.n) := by
    rcases g.even with ⟨a,ha⟩
    unfold Vcount
    rw [ha]
    use a*((a+a)*((a+a)*(a+a)))
    ring
  rw [he.neg_pow]
  norm_num

theorem reindexed_charge_pair (n:ℕ) :
    Matrix.reindex (pairToSlot n).symm (pairToSlot n).symm (charge (n:=n))=pairMatrix (pairWeight n) := by
  ext i j
  rcases i with ⟨a,k⟩
  rcases j with ⟨b,l⟩
  obtain ⟨⟨s,c⟩,rfl⟩ := (finProdFinEquiv (m:=Vcount n) (n:=6)).surjective a
  obtain ⟨⟨t,d⟩,rfl⟩ := (finProdFinEquiv (m:=Vcount n) (n:=6)).surjective b
  simp only [Matrix.reindex_apply,Matrix.submatrix_apply,Equiv.symm_symm,pairToSlot,Equiv.trans_apply,
    Equiv.prodCongr_apply,Equiv.symm_apply_apply,Equiv.prodAssoc_apply,Equiv.refl_apply,charge,liftSpin,
    pairMatrix,pairWeight]
  by_cases hst:s=t
  · subst t
    have h : (finProdFinEquiv (s,c) : Fin (pairCount n))=finProdFinEquiv (s,d) ↔ c=d := by
      constructor
      · intro he
        exact congrArg Prod.snd (finProdFinEquiv.injective he)
      · intro he; subst d; rfl
    rw [if_congr h rfl rfl]
    simpa [Prod.map,pairMatrix] using localCharge_pair_matrix c d k l
  · have hh : (siteOrder n).symm s ≠ (siteOrder n).symm t := (siteOrder n).symm.injective.ne hst
    have hst' : (finProdFinEquiv (s,c) : Fin (pairCount n))≠finProdFinEquiv (t,d) := by
      intro he; exact hst (congrArg Prod.fst (finProdFinEquiv.injective he))
    simp [hh,hst']

theorem ordered_charge_pair_reindex (n:ℕ) :
    Matrix.reindex (pairCanonical n) (pairCanonical n) (pairMatrix (pairWeight n)) =
    (orderedMatrix (charge (n:=n))).submatrix (chargePairPerm n) (chargePairPerm n) := by
  rw [←reindexed_charge_pair]
  ext i j
  simp [Matrix.reindex_apply,Matrix.submatrix_apply,orderedMatrix,chargePairPerm]

theorem ordered_pair_positive (g:Geometry) :
    0<(pfaffianOrdered (slotCount g.n) (Matrix.reindex (pairCanonical g.n) (pairCanonical g.n) (pairMatrix (pairWeight g.n)))).re := by
  have h := standard_pf_positive (pairWeight g.n) (pairWeight_positive g)
  -- cast only the proved equal cardinality, not a basis permutation
  let N := slotCount g.n
  let R := pairCount g.n*2
  have he : R=N := pairCount_twice g.n
  let A : Matrix (Fin R) (Fin R) ℂ := Matrix.reindex finProdFinEquiv finProdFinEquiv (pairMatrix (pairWeight g.n))
  have cast_pf {N R:ℕ} (he:R=N) (A:Matrix (Fin R) (Fin R) ℂ) :
      pfaffianOrdered N (Matrix.reindex (finCongr he) (finCongr he) A)=pfaffianOrdered R A := by
    subst N
    simp [finCongr]
  change 0<(pfaffianOrdered N (Matrix.reindex (finCongr he) (finCongr he) A)).re
  rw [cast_pf]
  exact h

theorem actual_reference_charge_positive (g:Geometry) :
    0<(pfaffianOrdered (slotCount g.n) (orderedMatrix (charge (n:=g.n)))).re := by
  let π:=chargePairPerm g.n
  let T:Matrix (Fin (slotCount g.n)) (Fin (slotCount g.n)) ℂ := (π⁻¹).permMatrix ℂ
  have hdet:T.det=1 := by
    unfold T
    rw [Matrix.det_permutation,map_inv,chargePairPerm_even,inv_one]
    norm_num
  have he : Tᵀ*orderedMatrix (charge (n:=g.n))*T =
      (orderedMatrix (charge (n:=g.n))).submatrix π π := by
    unfold T
    rw [Matrix.transpose_permMatrix,inv_inv,PEquiv.toMatrix_toPEquiv_mul,
      PEquiv.mul_toMatrix_toPEquiv]
    rfl
  have hpf := pf_congr_even (slotCount_even g.n) (orderedMatrix (charge (n:=g.n))) T
  rw [hdet,one_mul,he,←ordered_charge_pair_reindex] at hpf
  rw [←hpf]
  exact ordered_pair_positive g

theorem actual_pointwise_massless_nonnegative (g:Geometry) (β:ℝ) (U:Config g.n)
    (h:gaugeDensity β U≠0) : 0≤(vacuum U 0).re := by
  have hh := vacuum_massless_nonnegative_of_orientation β U h (actual_reference_charge_positive g)
  exact hh.elim le_of_lt (fun he=>he.ge)

theorem actual_pointwise_massive_positive (g:Geometry) (β:ℝ) (U:Config g.n)
    (h:gaugeDensity β U≠0) (m:ℝ) (hm:0<m) (hm1:m≤1) : 0<(vacuum U m).re :=
  vacuum_massive_positive_of_orientation β U h m hm hm1 (actual_reference_charge_positive g)

#print axioms actual_pointwise_massless_nonnegative
#print axioms actual_pointwise_massive_positive
#print axioms pairCount_twice
#print axioms chargePairPerm_block
#print axioms chargePairPerm_even
#print axioms pairWeight_positive
#print axioms reindexed_charge_pair
#print axioms ordered_charge_pair_reindex
#print axioms ordered_pair_positive
#print axioms actual_reference_charge_positive
#print axioms localPairPerm_explicit
#print axioms localPairPerm_even
#print axioms localPairWeight_prod
#print axioms chargeSpin_literal
#print axioms localCharge_pair_matrix
end
end XuGap.ActualU2ChargeOrientation
