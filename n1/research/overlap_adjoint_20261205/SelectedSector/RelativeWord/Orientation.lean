import OrderedBound.Sharp

/-! Count pair-preserving summands including the internal order of each pair. -/
namespace XuGap.RelativeWord
noncomputable section
open scoped BigOperators

section
open ActualU2PairPfStandard ActualFiniteSU2OverlapU01 ActualU2PfaffianCongruence
open Equiv Equiv.Perm
open scoped Matrix
variable {r : ℕ}

def group (r : ℕ) : (Perm (Fin r) × (Fin r → Perm (Fin 2))) ≃
    {π : Perm (PairIndex r) // ∀ j, (π (j,0)).1 = (π (j,1)).1} := by
  apply Equiv.ofBijective (fun x => ⟨prodCongrLeft (fun _:Fin 2 => x.1) * prodCongrRight x.2,
    fun _ => rfl⟩)
  constructor
  · rintro ⟨σ,τ⟩ ⟨σ',τ'⟩ e
    have h : prodCongrLeft (fun _:Fin 2 => σ) * prodCongrRight τ =
        prodCongrLeft (fun _:Fin 2 => σ') * prodCongrRight τ' := congrArg Subtype.val e
    apply Prod.ext
    · apply Equiv.ext
      intro j
      exact congrArg (fun π : Perm (PairIndex r) => (π (j,0)).1) h
    · funext j
      apply Equiv.ext
      intro k
      exact congrArg (fun π : Perm (PairIndex r) => (π (j,k)).2) h
  · rintro ⟨π,h⟩
    obtain ⟨σ,τ,e⟩ := pair_perm_factor π h
    exact ⟨(σ,τ),Subtype.ext e.symm⟩

theorem count (r : ℕ) :
    Fintype.card {π : Perm (PairIndex r) // ∀ j, (π (j,0)).1 = (π (j,1)).1} =
      2^r * Nat.factorial r := by
  rw [← Fintype.card_congr (group r),Fintype.card_prod,Fintype.card_fun]
  simp only [Fintype.card_perm,Fintype.card_fin,Nat.factorial_two,mul_comm]

theorem total (b : Fin r → ℂ) :
    (∑ π : Perm (PairIndex r), ((sign π:ℤ):ℂ) *
      ∏ j, pairMatrix b (π (j,0)) (π (j,1))) =
        (2^r * (Nat.factorial r : ℂ)) * ∏ j, b j := by
  simp_rw [pair_term]
  rw [← Finset.sum_filter,Finset.sum_const,← Fintype.card_subtype,count,nsmul_eq_mul]
  push_cast
  rfl

end

/-! The original normalization gives exactly the signed product of pair entries, also for zero entries. -/
section
open ActualU2PairPfStandard ActualFiniteSU2OverlapU01 ActualU2PfaffianCongruence
open Equiv Equiv.Perm
open scoped Matrix
variable {r : ℕ}

theorem standard (b : Fin r → ℂ) :
    pfaffianOrdered (r*2) (Matrix.reindex finProdFinEquiv finProdFinEquiv (pairMatrix b)) =
      ∏ j, b j := by
  rw [actual_pf_alternating,pairedAlternating_apply]
  simp only [Pi.basisFun_apply,Matrix.toBilin'_single]
  let e : PairIndex r ≃ Fin (r*2) := finProdFinEquiv
  let term (π : Perm (Fin (r*2))) : ℂ := ((sign π:ℤ):ℂ) *
    ∏ j : Fin r, (Matrix.reindex finProdFinEquiv finProdFinEquiv (pairMatrix b))
      (π (e (j,0))) (π (e (j,1)))
  have h : (∑ π, term π) = (2^r * (Nat.factorial r : ℂ)) * ∏ j, b j := by
    rw [← total]
    refine Fintype.sum_equiv e.symm.permCongr _ _ fun π => ?_
    unfold term
    rw [sign_permCongr]
    congr 1
  change ((2:ℂ)^r*(Nat.factorial r:ℂ))⁻¹ * ∑ π, term π = _
  rw [h]
  exact inv_mul_cancel_left₀ (OrderedBound.divisor_ne r) _

theorem cast {N R : ℕ} (he : R=N) (A : Matrix (Fin R) (Fin R) ℂ) :
    pfaffianOrdered N (Matrix.reindex (finCongr he) (finCongr he) A) =
      pfaffianOrdered R A := by
  subst N
  simp [finCongr]

end

/-! The original spin and color order has unit vacuum at mass one on every even side. -/
section
open ActualU2PairPfStandard ActualFiniteSU2OverlapU01 ActualU2PfaffianCongruence
open Equiv Equiv.Perm
open scoped Matrix
variable {r : ℕ}
open ActualU2ChargeOrientation ActualU2VacuumSign

theorem amplitude (n : ℕ) : (∏ j, pairWeight n j) = (-1:ℂ)^Vcount n := by
  calc
    _ = ∏ p : Fin (Vcount n) × Fin 6, localPairWeight p.2 :=
      Fintype.prod_equiv (finProdFinEquiv (m:=Vcount n) (n:=6)).symm _ _ (fun _ => rfl)
    _ = _ := by
      rw [Fintype.prod_prod_type]
      simp only [localPairWeight_prod,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

theorem reference (n : ℕ) :
    pfaffianOrdered (slotCount n) (orderedMatrix (charge (n:=n))) = (-1:ℂ)^Vcount n := by
  let π := chargePairPerm n
  let T : Matrix (Fin (slotCount n)) (Fin (slotCount n)) ℂ := (π⁻¹).permMatrix ℂ
  have d : T.det = 1 := by
    unfold T π
    rw [Matrix.det_permutation,map_inv,chargePairPerm_even,inv_one]
    norm_num
  have t : Tᵀ * orderedMatrix (charge (n:=n)) * T =
      (orderedMatrix (charge (n:=n))).submatrix π π := by
    unfold T
    rw [Matrix.transpose_permMatrix,inv_inv,PEquiv.toMatrix_toPEquiv_mul,
      PEquiv.mul_toMatrix_toPEquiv]
    rfl
  have p := pf_congr_even (slotCount_even n) (orderedMatrix (charge (n:=n))) T
  rw [d,one_mul,t,← ordered_charge_pair_reindex] at p
  rw [← p,← amplitude]
  exact (cast (pairCount_twice n)
    (Matrix.reindex finProdFinEquiv finProdFinEquiv (pairMatrix (pairWeight n)))).trans
      (standard (pairWeight n))

theorem orientation (n : ℕ) (e : Even n) :
    pfaffianOrdered (slotCount n) (orderedMatrix (charge (n:=n))) = 1 := by
  rw [reference,(e.mul_right (n*(n*n))).neg_one_pow]

end

end
end XuGap.RelativeWord
#print axioms XuGap.RelativeWord.group
#print axioms XuGap.RelativeWord.count
#print axioms XuGap.RelativeWord.total
#print axioms XuGap.RelativeWord.standard
#print axioms XuGap.RelativeWord.cast
#print axioms XuGap.RelativeWord.amplitude
#print axioms XuGap.RelativeWord.reference
#print axioms XuGap.RelativeWord.orientation
