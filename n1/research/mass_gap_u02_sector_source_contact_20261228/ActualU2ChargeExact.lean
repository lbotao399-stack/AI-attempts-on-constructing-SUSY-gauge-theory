import XuGap.ActualU2PairPfExact
namespace XuGap.ActualU2ChargeExact
noncomputable section
open scoped Matrix BigOperators
open Equiv Equiv.Perm ActualFiniteSU2OverlapU01 ActualU2PairPfStandard ActualU2PairPfExact ActualU2PfaffianCongruence ActualU2VacuumSign ActualU2ChargeOrientation
theorem pairWeight_one (g:Geometry) : (∏ j,pairWeight g.n j)=1 := by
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

theorem ordered_pair_exact (n:ℕ) (b:Fin (pairCount n)→ℂ) :
    pfaffianOrdered (slotCount n) (Matrix.reindex (pairCanonical n) (pairCanonical n) (pairMatrix b))=∏ j,b j := by
  have h:=standard_pf_exact b
  let N := slotCount n
  let R := pairCount n*2
  have he : R=N := pairCount_twice n
  let A : Matrix (Fin R) (Fin R) ℂ := Matrix.reindex finProdFinEquiv finProdFinEquiv (pairMatrix b)
  have cast_pf {N R:ℕ} (he:R=N) (A:Matrix (Fin R) (Fin R) ℂ) :
      pfaffianOrdered N (Matrix.reindex (finCongr he) (finCongr he) A)=pfaffianOrdered R A := by
    subst N
    simp [finCongr]
  change pfaffianOrdered N (Matrix.reindex (finCongr he) (finCongr he) A)=_
  rw [cast_pf]
  exact h

theorem actual_reference_pf_one (g:Geometry) :
    pfaffianOrdered (slotCount g.n) (orderedMatrix (charge (n:=g.n)))=1 := by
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
  rw [hdet,one_mul,he,←ordered_charge_pair_reindex,ordered_pair_exact,pairWeight_one] at hpf
  exact hpf.symm

theorem actual_auxiliary_pf_one (g:Geometry) :
    pfaffianOrdered (slotCount g.n) (orderedMatrix (-charge (n:=g.n)))=1 := by
  let π:=chargePairPerm g.n
  let T:Matrix (Fin (slotCount g.n)) (Fin (slotCount g.n)) ℂ := (π⁻¹).permMatrix ℂ
  have hdet:T.det=1 := by
    unfold T
    rw [Matrix.det_permutation,map_inv,chargePairPerm_even,inv_one]
    norm_num
  have he : Tᵀ*orderedMatrix (-charge (n:=g.n))*T =
      ((orderedMatrix (-charge (n:=g.n))).submatrix π π) := by
    unfold T
    rw [Matrix.transpose_permMatrix,inv_inv,PEquiv.toMatrix_toPEquiv_mul,
      PEquiv.mul_toMatrix_toPEquiv]
    rfl
  have hh : (orderedMatrix (-charge (n:=g.n))).submatrix π π =
      Matrix.reindex (pairCanonical g.n) (pairCanonical g.n) (pairMatrix (fun j=>-pairWeight g.n j)) := by
    change -(orderedMatrix (charge (n:=g.n))).submatrix (chargePairPerm g.n) (chargePairPerm g.n)=_
    rw [←ordered_charge_pair_reindex]
    ext i j
    simp only [Matrix.neg_apply,Matrix.reindex_apply,Matrix.submatrix_apply,pairMatrix]
    split_ifs <;> simp_all
  have hp : (∏ j, -pairWeight g.n j)=1 := by
    have hp : (∏ j, -pairWeight g.n j) = ∏ j, (-1:ℂ)*pairWeight g.n j := by
      apply Finset.prod_congr rfl
      intro j _
      rw [neg_one_mul]
    rw [hp]
    rw [Finset.prod_mul_distrib,pairWeight_one,mul_one,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    have hr : Even (pairCount g.n) := by use Vcount g.n*3; ring
    rw [hr.neg_pow]
    norm_num
  have hpf:=pf_congr_even (slotCount_even g.n) (orderedMatrix (-charge (n:=g.n))) T
  rw [hdet,one_mul,he,hh,ordered_pair_exact,hp] at hpf
  exact hpf.symm
#print axioms pairWeight_one
#print axioms ordered_pair_exact
#print axioms actual_reference_pf_one
#print axioms actual_auxiliary_pf_one
end
end XuGap.ActualU2ChargeExact
