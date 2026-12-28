import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Push
namespace XuGap.NativeCommonResidue947
noncomputable section

/-- Actual original admitted cutoff depths. Unboundedness, not
an independently chosen new cutoff trajectory, is the input. -/
def Unbounded (D:ℕ→Prop):Prop:=∀N:ℕ,∃d:ℕ,N≤d ∧ D d

def residue (D:ℕ→Prop) (k r:ℕ):ℕ→Prop:=fun d=>D d ∧ d%k=r

def tail (D:ℕ→Prop) (b:ℕ):ℕ→Prop:=fun d=>D d ∧ b<d

theorem tail_unbounded (D:ℕ→Prop) (hD:Unbounded D) (b:ℕ):
    Unbounded (tail D b):=by
  intro N
  obtain ⟨d,hd,hD'⟩:=hD (max N (b+1))
  exact ⟨d,(le_max_left _ _).trans hd,hD',by omega⟩

/-- One of the finitely many real residues of the previously
retained depth set recurs arbitrarily far out. -/
theorem recurring_residue (D:ℕ→Prop) (hD:Unbounded D) (k:ℕ) (hk:0<k):
    ∃r:Fin k,Unbounded (residue D k r.val):=by
  classical
  by_contra h
  have hbad:∀r:Fin k,∃N:ℕ,∀d:ℕ,N≤d→¬residue D k r.val d:=by
    intro r
    have hn:¬Unbounded (residue D k r.val):=fun hr=>h ⟨r,hr⟩
    unfold Unbounded at hn
    push_neg at hn
    exact hn
  choose B hB using hbad
  let N:ℕ:=(Finset.univ:Finset (Fin k)).sup B
  obtain ⟨d,hd,hDd⟩:=hD (N+1)
  let r:Fin k:=⟨d%k,Nat.mod_lt _ hk⟩
  have hb:B r≤N:=Finset.le_sup (f:=B) (Finset.mem_univ r)
  exact hB r d (by omega) ⟨hDd,rfl⟩

/-- Divisibility of the literal original step exponents makes
every witness in the finer residue agree with the old class. -/
theorem compatible_residue (k l r b d:ℕ) (hkl:k∣l)
    (hb:b%l=r) (hd:d%l=r):
    d%k=b%k:=by
  rw [←Nat.mod_mod_of_dvd d hkl,←Nat.mod_mod_of_dvd b hkl,hb,hd]

/-- If two old levels in the same residue are ordered, exactly
a finite number of whole old-ratio steps connects them. -/
theorem whole_steps (k b d:ℕ) (hbd:b≤d) (hmod:d%k=b%k):
    ∃m:ℕ,d=b+k*m:=by
  have h1:=Nat.mod_add_div d k
  have h2:=Nat.mod_add_div b k
  have hdq:b/k≤d/k:=Nat.div_le_div_right hbd
  refine ⟨d/k-b/k,?_⟩
  rw [Nat.mul_sub_left_distrib]
  omega

end
end XuGap.NativeCommonResidue947
#print axioms XuGap.NativeCommonResidue947.tail_unbounded
#print axioms XuGap.NativeCommonResidue947.recurring_residue
#print axioms XuGap.NativeCommonResidue947.compatible_residue
#print axioms XuGap.NativeCommonResidue947.whole_steps

