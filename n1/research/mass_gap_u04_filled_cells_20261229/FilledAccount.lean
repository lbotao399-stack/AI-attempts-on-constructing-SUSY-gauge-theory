import XuGap.FilledPlan
import XuGap.FilledCover

/-!
# The account for a filled observation

The price of each newly extracted mixed term is charged to the
level where it is extracted. Terminal mixed arrays are included
in that level's mixed account. The single-group scalar account
is separate from the array recursion.
-/

noncomputable section
open Real
namespace XuGap.Filled

variable {Λ ι : Type} {S : Scale} {B : Data}

structure Account [DecidableEq ι] (P : Plan S B) (Y : ℕ → Sheet Λ)
    (N cells : ℕ) (s : Finset ι) (x : ι → Entry Λ) where
  rem : Finset ι
  terminal : Finset ι
  mix : ℕ → Finset ι
  cover : s ⊆ rem ∪ terminal ∪ (Finset.range (N+1)).biUnion mix
  scalars : ∑ i ∈ rem, price P.r 0 (x i) ≤ cells * B.M
  degree : ∀ i ∈ terminal, ((x i).labels.card:ℝ) ≤ S.p
  single : Tickets terminal x (Y B.t) (Y B.t).localSet
    (cells * B.v * exp (4*S.d B.t))
  mixed : ∀ l ≤ N, Tickets (mix l) x (Y l) (Y l).crossSet
    (cells * B.v * exp (4*S.d l))

variable [DecidableEq Λ] [DecidableEq ι] {P : Plan S B} {Y : ℕ → Sheet Λ}
    {N cells : ℕ} {s : Finset ι} {x : ι → Entry Λ} (A : Account P Y N cells s x)

theorem Account.total_mixed (h : Inputs S P.O Y N B.G B.C) :
    ∑ l ∈ Finset.range (N+1), ∑ i ∈ A.mix l, price P.r 0 (x i) ≤
      cells * B.v * P.b * P.O.density := by
  apply P.O.volume_bound _ _ (mul_nonneg (Nat.cast_nonneg _) B.hv) P.b_nn
  intro l hl
  have le := Nat.le_of_lt_succ (Finset.mem_range.mp hl)
  exact (A.mixed l le).pay (h.mixed P.pos P.unit P.small le)
    (mul_nonneg P.b_nn (P.O.mixed_pos l).le) P.r_pos.le

include A in
theorem Account.total (h : Inputs S P.O Y N B.G B.C) (ht : B.t ≤ N) :
    ∑ i ∈ s, price P.r 0 (x i) ≤ cells * P.cost := by
  refine (cover_sum (fun i => price P.r 0 (x i)) (fun i => price_nonneg P.r_pos.le _ _)
    s A.rem A.terminal _ A.mix A.cover).trans ?_
  have hterm := h.terminal P.pos P.unit ht A.single A.degree
  refine (add_le_add (add_le_add A.scalars hterm) (A.total_mixed h)).trans_eq ?_
  unfold Plan.cost Plan.b
  ring

#print axioms XuGap.Filled.Account
#print axioms XuGap.Filled.Account.total_mixed
#print axioms XuGap.Filled.Account.total

end XuGap.Filled
