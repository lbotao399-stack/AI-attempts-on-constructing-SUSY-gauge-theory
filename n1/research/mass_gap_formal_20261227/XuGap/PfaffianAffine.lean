import XuGap.PfaffianOrder

/-!
# Pfaffian changes on a single row and its column

In each permutation there is only one pair containing the selected
slot. A perturbation supported on its row and column enters affinely.
This identity is polynomial even at a singular skew matrix.
-/

noncomputable section
open Matrix Equiv
namespace XuGap

variable {P : Type*} [Fintype P] [DecidableEq P]

theorem pairingWord_affine (A B : CBlock (Paired P)) (a : Paired P)
    (hb : ∀ i j, i ≠ a → j ≠ a → B i j = 0) (σ : Perm (Paired P)) (t : ℂ) :
    pairingWord (A + t • B) σ =
      pairingWord A σ + t * (pairingWord (A + B) σ - pairingWord A σ) := by
  let k := (σ.symm a).1
  let value := fun (M : CBlock (Paired P)) (p : P) => M (σ (p,0)) (σ (p,1))
  let tail := fun M => ∏ p ∈ Finset.univ.erase k, value M p
  have split (M : CBlock (Paired P)) : pairingWord M σ = value M k * tail M :=
    (Finset.mul_prod_erase _ (value M) (Finset.mem_univ k)).symm
  have hn {p : P} (hp : p ≠ k) (i : Fin 2) : σ (p,i) ≠ a := by
    intro he
    apply hp
    unfold k
    rw [← he, σ.symm_apply_apply]
  have ht (s : ℂ) : tail (A + s • B) = tail A := by
    apply Finset.prod_congr rfl
    intro p hp
    have h := (Finset.mem_erase.mp hp).1
    simp only [value, add_apply, smul_apply, hb _ _ (hn h 0) (hn h 1), smul_zero, add_zero]
  have h1 : tail (A+B) = tail A := by simpa only [one_smul] using ht 1
  rw [split, split, split, ht, h1]
  simp only [value, add_apply, smul_apply, smul_eq_mul]
  ring

theorem orderedPf_affine (A B : CBlock (Paired P)) (a : Paired P)
    (hb : ∀ i j, i ≠ a → j ≠ a → B i j = 0) (t : ℂ) :
    orderedPf (A + t • B) = orderedPf A + t * (orderedPf (A+B) - orderedPf A) := by
  simp only [orderedPf, berezinTop, pairingWord_affine A B a hb, mul_add, mul_sub,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_left_comm _ t, ← Finset.mul_sum]
  ring

variable {n : ℕ} [NeZero n]

theorem orientedPf_affine (A B : CBlock (FullSlot n)) (a : FullSlot n)
    (hb : ∀ i j, i ≠ a → j ≠ a → B i j = 0) (t : ℂ) :
    orientedPf (A + t • B) = orientedPf A + t * (orientedPf (A+B) - orientedPf A) := by
  let e := physicalOrder n
  have he (i : Paired (MajoranaPairs n)) (hi : i ≠ e.symm a) : e i ≠ a :=
    fun h => hi ((e.eq_symm_apply).mpr h)
  exact orderedPf_affine (A.submatrix e e) (B.submatrix e e) (e.symm a)
    (fun i j hi hj => hb _ _ (he i hi) (he j hj)) t

end XuGap

#print axioms XuGap.pairingWord_affine
#print axioms XuGap.orderedPf_affine
#print axioms XuGap.orientedPf_affine
