import VacuumRank.Channels
import VacuumRank.Packet

/-! Weighted sums of physical lists. The observer has no role in the
definition of the two massless projections or in their rank events. -/

namespace VacuumRank

variable {Ω ι S : Type} [Fintype ι] [Fintype S] {k : ℕ}

structure Split (Ω ι S : Type) [Fintype ι] (k : ℕ) where
  high : Ω → Matrix ι ι ℂ
  low : Ω → Matrix ι ι ℂ
  block : Ω → S → Channels k
  weight : Ω → S → ℂ
  rRank : ∀ x z, (block x z).regular.rank ≤ (high x).rank
  sRank : ∀ x z, (block x z).soft.rank ≤ (low x).rank
  normal : ∀ x z a b, ‖(block x z).regular a b‖ + ‖(block x z).soft a b‖ ≤ 2

variable (P : Split Ω ι S k) (R T : ℝ)

def joint (i : ℕ) : Set Ω :=
  {x | 2*i ≤ (P.high x).rank ∧ 2*(k-i) ≤ (P.low x).rank}

noncomputable def sector (i : ℕ) (x : Ω) : ℂ :=
  ∑ z, P.weight x z * restore (P.block x z) R T i

noncomputable def assembled (x : Ω) : ℂ :=
  ∑ z, P.weight x z * ∑ i ∈ Finset.range (k+1), restore (P.block x z) R T i

theorem sectors_sum (x : Ω) :
    (∑ i ∈ Finset.range (k+1), sector P R T i x) = assembled P R T x := by
  simp only [sector, assembled, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem support_joint (i : ℕ) (hi : i ≤ k) (x : Ω) (hx : x ∉ joint P i) :
    sector P R T i x = 0 := by
  refine Finset.sum_eq_zero fun z _ => ?_
  have hz : (P.block x z).group i = 0 := by
    by_contra h
    obtain ⟨hr, hs⟩ := two_ranks _ _ hi h
    exact hx ⟨hr.trans (P.rRank x z), hs.trans (P.sRank x z)⟩
  simp [restore, hz]

/-- Cost per grouped coefficient. All dependence on the two height
floors is displayed by the final two powers. -/
noncomputable def sectorCost (k i : ℕ) (C R T : ℝ) : ℝ :=
  C * (price k 2 * interpolation k i * R^i * T^(k-i))

theorem sector_le {C : ℝ} (hR : 0 ≤ R) (hT : 0 ≤ T)
    (i : ℕ) (hi : i ≤ k) (x : Ω) (hw : ∑ z, ‖P.weight x z‖ ≤ C) :
    ‖sector P R T i x‖ ≤ sectorCost k i C R T := by
  have hi' : 0 ≤ interpolation k i :=
    Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hp := price_pos k (by norm_num : (0:ℝ) < 2)
  unfold sector sectorCost
  refine (norm_sum_le _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hw (by positivity))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun z _ => ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left
    (restored_price _ hR hT (P.normal x z) i hi) (norm_nonneg _)

/-- With regular rank less than r+j, all terms with fewer than
h ultrasoft pairs vanish whenever 2*(k+1-h) ≥ r+j. -/
theorem many_soft (x : Ω) (i : ℕ) (hi : i ≤ k) {r j h : ℕ}
    (hsmall : (P.high x).rank < r+j) (hbudget : r+j ≤ 2*(k+1-h)) (hn : k-i < h) :
    sector P R T i x = 0 := by
  apply support_joint P R T i hi
  intro hx
  have : 2*i ≤ (P.high x).rank := hx.1
  omega

end VacuumRank

#print axioms VacuumRank.Split
#print axioms VacuumRank.joint
#print axioms VacuumRank.sector
#print axioms VacuumRank.assembled
#print axioms VacuumRank.sectors_sum
#print axioms VacuumRank.support_joint
#print axioms VacuumRank.sectorCost
#print axioms VacuumRank.sector_le
#print axioms VacuumRank.many_soft
