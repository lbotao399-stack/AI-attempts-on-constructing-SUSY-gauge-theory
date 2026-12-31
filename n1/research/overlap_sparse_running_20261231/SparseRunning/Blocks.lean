import SparseRunning.Backwards

/-! Subsequential vanishing on consecutive blocks, one point per root counted with multiplicity. Adapted from Flow.small_of_roots. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped ENNReal
open LatticeDag LatticeDag.Flow
open Polynomial
namespace SparseRunning

def Blocks (d : ℕ) (a : ℕ → ℂ) : Prop :=
  ∃ p : ℕ → ℕ, Tendsto p atTop atTop ∧
    ∀ k < d, Tendsto (fun j => a (p j + k)) atTop (𝓝 0)

theorem restrict_blocks {d m : ℕ} {a : ℕ → ℂ} (h : Blocks d a) (hm : m ≤ d) :
    Blocks m a := by
  obtain ⟨p, hp, b⟩ := h
  exact ⟨p,hp,fun k hk => b k (hk.trans_le hm)⟩

theorem many_roots (s : Multiset ℂ) : ∀ a : ℕ → ℂ, Blocks s.card a → Small (aeval S (s.map fun z => X - C z).prod a) → Small a := by
  induction s using Multiset.induction_on with
  | empty => intro a _ h; simpa using h
  | cons z s ih =>
    intro a ha h
    rw [Multiset.card_cons] at ha
    obtain ⟨p,hp,hh⟩ := ha
    have e (m) : (S - algebraMap ℂ _ z) a m = a (m + 1) - z * a m := by
      rw [LinearMap.sub_apply, Pi.sub_apply, Module.algebraMap_end_apply]; rfl
    refine one_root z hp (by simpa using hh 0 (Nat.succ_pos _)) ?_
    have : Small ((S - algebraMap ℂ _ z) a) := by
      refine ih _ ?_ ?_
      · refine ⟨p,hp,fun k hk => ?_⟩
        have t := (hh (k+1) (Nat.succ_lt_succ hk)).sub
          ((hh k (Nat.lt_succ_of_lt hk)).const_mul z)
        rw [mul_zero, sub_zero] at t
        exact t.congr fun j => by rw [e, Nat.add_assoc]
      · rwa [Multiset.map_cons, Multiset.prod_cons, mul_comm, map_mul, Module.End.mul_apply, map_sub, aeval_X, aeval_C] at h
    exact (funext e : (S - algebraMap ℂ _ z) a = _) ▸ this

end SparseRunning

#print axioms SparseRunning.restrict_blocks
#print axioms SparseRunning.many_roots
