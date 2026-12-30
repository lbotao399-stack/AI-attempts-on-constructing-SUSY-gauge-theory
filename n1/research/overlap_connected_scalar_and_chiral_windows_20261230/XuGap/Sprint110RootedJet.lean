import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-! Mixed derivatives of a single normalized scalar series in square-zero
commuting marks. The distinguished root does not occur in the follower set. -/
noncomputable section
open Finset Filter Topology

namespace XuGap.Sprint110
variable {ι : Type*} [DecidableEq ι]

/-- With and without the root, respectively, the moment tables are g and f.
The recursion inverts the convolution with f, whose empty entry is one. -/
def jet (f g : Finset ι → ℂ) : Finset ι → ℂ :=
  Finset.strongInduction (p := fun _ : Finset ι => ℂ) fun S rec =>
    g S - ∑ T ∈ S.ssubsets.attach, rec T.1 (mem_ssubsets.mp T.2) * f (S \ T.1)

theorem jet_step (f g : Finset ι → ℂ) (S : Finset ι) :
    jet f g S = g S - ∑ T ∈ S.ssubsets, jet f g T * f (S \ T) := by
  unfold jet
  rw [Finset.strongInduction_eq]
  congr 1
  exact Finset.sum_attach _ (fun T => jet f g T * f (S \ T))

theorem jet_identity (f g : Finset ι → ℂ) (hf : f ∅ = 1) (S : Finset ι) :
    ∑ T ∈ S.powerset, jet f g T * f (S \ T) = g S := by
  rw [← Finset.sum_erase_add _ _ (Finset.mem_powerset.mpr (Subset.refl S))]
  rw [sdiff_self, show (⊥ : Finset ι) = ∅ from rfl, hf, mul_one, jet_step f g S]
  exact add_sub_cancel _ _

/-- The normalized even moments of a symmetric pair of square roots. -/
def evenM (n : ℕ) : ℂ := if n % 2 = 0 then 1 else 0

/-- Values indexed by the number of followers, through total degree six. -/
def plateau (n : ℕ) : ℂ :=
  if n = 1 then 1 else if n = 3 then -2 else if n = 5 then 16 else 0

theorem evenM_succ (n : ℕ) : evenM n + evenM (n+1) = 1 := by
  unfold evenM
  split_ifs <;> first | omega | simp

theorem plateau_convolution (n : ℕ) (hn : n ≤ 5) :
    ∑ j ∈ range (n+1), n.choose j • (plateau j * evenM (n-j)) = evenM (n+1) := by
  interval_cases n <;>
    norm_num [sum_range_succ, Nat.choose, plateau, evenM, nsmul_eq_mul]

theorem jet_even (S : Finset ι) (hs : S.card ≤ 5) :
    jet (fun T => evenM T.card) (fun T => evenM (T.card+1)) S = plateau S.card := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    have hid : ∑ T ∈ S.powerset, plateau T.card * evenM (S \ T).card = evenM (S.card+1) := by
      rw [sum_powerset, ← plateau_convolution _ hs]
      apply sum_congr rfl
      intro i _
      rw [← card_powersetCard i S, ← sum_const]
      apply sum_congr rfl
      intro T ht
      obtain ⟨hsu, hc⟩ := mem_powersetCard.mp ht
      rw [card_sdiff hsu, hc]
    rw [← Finset.sum_erase_add _ _ (Finset.mem_powerset.mpr (Subset.refl S)),
        sdiff_self, show (⊥ : Finset ι) = ∅ from rfl, card_empty, show evenM 0 = 1 from rfl, mul_one] at hid
    rw [jet_step, ← hid, sub_eq_iff_eq_add, add_comm (plateau S.card)]
    -- All proper subsets use the same physical table.
    congr 1
    apply sum_congr rfl
    intro T ht
    have h := Finset.mem_ssubsets.mp ht
    rw [ih T h (le_trans (card_lt_card h).le hs)]

theorem jet_constant (S : Finset ι) :
    jet (fun _ => 1) (fun _ => 1) S = if S = ∅ then 1 else 0 := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rw [jet_step]
    by_cases h : S = ∅
    · simp [h, Finset.ssubsets]
    rw [if_neg h, Finset.sum_eq_single_of_mem ∅ (empty_mem_ssubsets (nonempty_iff_ne_empty.mpr h))]
    · rw [ih _ (mem_ssubsets.mp (empty_mem_ssubsets (nonempty_iff_ne_empty.mpr h)))]
      simp
    · intro T ht hne
      rw [ih T (mem_ssubsets.mp ht), if_neg hne, zero_mul]

end XuGap.Sprint110

#print axioms XuGap.Sprint110.jet_step
#print axioms XuGap.Sprint110.jet_identity
#print axioms XuGap.Sprint110.evenM_succ
#print axioms XuGap.Sprint110.plateau_convolution
#print axioms XuGap.Sprint110.jet_even
#print axioms XuGap.Sprint110.jet_constant
