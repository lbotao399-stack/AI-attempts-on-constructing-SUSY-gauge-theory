import XuGap.ActualFiniteSU2OverlapU01
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
namespace XuGap.ActualFiniteBerezinU01
noncomputable section
open scoped Matrix BigOperators
open Finset
open XuGap.ActualFiniteSU2OverlapU01

/-- Berezin top read in the fixed increasing orientation: a repeated slot is
zero; a permutation of all slots has its exact exterior sign. -/
def topRead (N : ℕ) (i : Fin N → Fin N) : ℂ :=
  if h : Function.Bijective i then ((Equiv.Perm.sign (Equiv.ofBijective i h) : ℤ):ℂ)
  else 0

def bijectionRows (N : ℕ) :
    Equiv.Perm (Fin N) ≃ {i : Fin N → Fin N // Function.Bijective i} where
  toFun π := ⟨π,π.bijective⟩
  invFun i := Equiv.ofBijective i.val i.property
  left_inv π := by ext j; rfl
  right_inv i := by apply Subtype.ext; rfl

private theorem sum_top_read (N : ℕ) (g : (Fin N→Fin N)→ℂ) :
    (∑ i : Fin N→Fin N, topRead N i*g i)=
      ∑ π : Equiv.Perm (Fin N), ((Equiv.Perm.sign π : ℤ):ℂ)*g π := by
  classical
  symm
  apply Fintype.sum_of_injective (fun π : Equiv.Perm (Fin N) => (π : Fin N → Fin N))
  · intro π τ h
    apply Equiv.ext
    intro x
    exact congrFun h x
  · intro i hi
    unfold topRead
    have hn : ¬ Function.Bijective i := fun hb => hi ⟨Equiv.ofBijective i hb,rfl⟩
    rw [dif_neg hn,zero_mul]
  · intro π
    unfold topRead
    rw [dif_pos π.bijective]
    have he : Equiv.ofBijective (π : Fin N→Fin N) π.bijective=π := by ext j; rfl
    rw [he]

/-- Direct expanded product of k linear fields and r quadratic factors in
the positive exponent (the denominator 2^r r! is the Taylor coefficient).
Only total length N contributes, and topRead implements the exterior signs.
This uses every assignment of Grassmann indices, not a determinant root. -/
def expandedWord (N k : ℕ) (A : Matrix (Fin N) (Fin N) ℂ)
    (f : Fin k → Fin N → ℂ) : ℂ :=
  if hN : N=0 then if k=0 then 1 else 0 else
    if k≤N ∧ (N-k)%2=0 then
      let r := (N-k)/2
      let iAt : ℕ → Fin N := fun i => ⟨i%N, Nat.mod_lt _ (Nat.pos_of_ne_zero hN)⟩
      (∑ i : Fin N→Fin N, topRead N i *
        (∏ j : Fin k, f j (i (iAt j.val))) *
        (∏ j : Fin r, A (i (iAt (k+2*j.val))) (i (iAt (k+2*j.val+1))))) /
        ((2:ℂ)^r*(Nat.factorial r:ℂ))
    else 0

theorem ordered_eq_expanded (N k : ℕ) (A : Matrix (Fin N) (Fin N) ℂ)
    (f : Fin k → Fin N → ℂ) : orderedWord N k A f=expandedWord N k A f := by
  classical
  unfold orderedWord expandedWord
  split
  · rfl
  · split
    · simp only
      congr 1
      simpa only [mul_assoc] using (sum_top_read N
        (fun i => (∏ j : Fin k, f j (i ⟨j.val%N,Nat.mod_lt _ (Nat.pos_of_ne_zero ‹N≠0›)⟩)) *
          ∏ j : Fin ((N-k)/2),
            A (i ⟨(k+2*j.val)%N,Nat.mod_lt _ (Nat.pos_of_ne_zero ‹N≠0›)⟩)
              (i ⟨(k+2*j.val+1)%N,Nat.mod_lt _ (Nat.pos_of_ne_zero ‹N≠0›)⟩))).symm
    · rfl

theorem top_repeat_zero (N : ℕ) (i : Fin N→Fin N)
    (h : ¬ Function.Injective i) : topRead N i=0 := by
  unfold topRead
  rw [dif_neg (fun hb => h hb.injective)]

theorem ordered_odd_zero (N k : ℕ) (A : Matrix (Fin N) (Fin N) ℂ)
    (f : Fin k → Fin N → ℂ) (hN : N≠0) (h : (N-k)%2≠0) :
    orderedWord N k A f=0 := by
  simp [orderedWord,hN,h]

theorem valid_pair_indices (N k : ℕ) (hk : k≤N) (he : (N-k)%2=0)
    (j : Fin ((N-k)/2)) : k+2*j.val+1<N := by omega

theorem ordered_slot_lex (n : ℕ) (i : Slot n) :
    (slotOrder n i).val = i.2.2.val+3*i.2.1.val+
      12*(i.1.2.2.2.val+n*i.1.2.2.1.val+(n*n)*i.1.2.1.val+
        (n*(n*n))*i.1.1.val) := rfl

#print axioms valid_pair_indices
#print axioms ordered_slot_lex
#print axioms ordered_eq_expanded
#print axioms top_repeat_zero
#print axioms ordered_odd_zero
end
end XuGap.ActualFiniteBerezinU01
