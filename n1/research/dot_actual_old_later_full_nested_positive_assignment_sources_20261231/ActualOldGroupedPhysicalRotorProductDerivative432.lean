import ActualOldGroupedStrikePositiveChain432
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Exact derivative product of the true original ordered
grouped blocks. The source coefficients at each actual
site pair are the actual H, capped T^k and tail T^r.
A fixed positive per-block derivative bound is a receipt
from its actual real rotor, not a derivative of the norm. -/
namespace XuGap.ActualMicroscopicRowsU01
open XuGap.ActualFiniteSU2OverlapU01 XuGap.Measured
open scoped BigOperators Matrix Matrix.L2OpNorm
noncomputable section
variable {n:ℕ}[NeZero n]

def actualOldGroupedBlockChainGerm432
    (H T R:Site n→Site n→ℝ→OldColorSpinBlock)(x y:Site n):
    (j:ℕ)→(Fin (j+1)→Site n)→ℝ→OldColorSpinBlock
  | 0,mid,τ=>H x (mid 0) τ*R (mid 0) y τ
  | j+1,mid,τ=>H x (mid 0) τ*
    actualOldGroupedBlockChainGerm432 T T R (mid 0) y j (fun i=>mid i.succ) τ
termination_by j mid τ=>j

theorem actualOldGroupedBlockChainGerm_eq432
    (H T R:Site n→Site n→ℝ→OldColorSpinBlock)(x y:Site n)
    (j:ℕ)(mid:Fin (j+1)→Site n)(τ:ℝ):
    actualOldGroupedBlockChainGerm432 H T R x y j mid τ=
      H x (mid 0) τ*
        (List.ofFn fun i:Fin j=>T (mid i.castSucc) (mid i.succ) τ).prod*
        R (mid (Fin.last j)) y τ:=by
  induction j generalizing H x with
  | zero=>simp [actualOldGroupedBlockChainGerm432]
  | succ j ih=>
    rw [actualOldGroupedBlockChainGerm432,ih T, List.ofFn_succ]
    simp [mul_assoc]

theorem actualOldGroupedBlockChainGerm_bound432
    (H T R:Site n→Site n→ℝ→OldColorSpinBlock)(Hp Tp Rp:Site n→Site n→ℝ)
    (hH:∀x y τ,‖H x y τ‖≤Hp x y)(hT:∀x y τ,‖T x y τ‖≤Tp x y)
    (hR:∀x y τ,‖R x y τ‖≤Rp x y)
    (x y:Site n)(j:ℕ)(mid:Fin (j+1)→Site n)(τ:ℝ):
    ‖actualOldGroupedBlockChainGerm432 H T R x y j mid τ‖≤
      actualOldGroupedPositiveChainPrice432 Hp Tp Rp x y j mid:=by
  induction j generalizing H Hp x with
  | zero=>
    simp [actualOldGroupedBlockChainGerm432,actualOldGroupedPositiveChainPrice432]
    exact (norm_mul_le _ _).trans (mul_le_mul (hH _ _ _) (hR _ _ _)
      (norm_nonneg _) ((norm_nonneg _).trans (hH _ _ _)))
  | succ j ih=>
    rw [actualOldGroupedBlockChainGerm432]
    have he:=ih T Tp hT (mid 0) (fun i=>mid i.succ)
    have hm:actualOldGroupedPositiveChainPrice432 Hp Tp Rp x y (j+1) mid=
        Hp x (mid 0)*actualOldGroupedPositiveChainPrice432 Tp Tp Rp (mid 0) y j
          (fun i=>mid i.succ):=by
      simpa [actualOldSiteSequenceHead432] using
        actualOldGroupedPositiveChainPrice_cons432 Hp Tp Rp x y (mid 0) j (fun i=>mid i.succ)
    rw [hm]
    exact (norm_mul_le _ _).trans (mul_le_mul (hH _ _ _) he
      (norm_nonneg _) ((norm_nonneg _).trans (hH _ _ _)))

/-- True product rule on every actual kept path with its
complete ordered block matrix product. The resulting real
derivative norm is dominated by the literal one-strike price
recurrence, all unstruck factors keep their original budget. -/
theorem actualOldGroupedBlockChainGerm_deriv_bound432
    (H T R:Site n→Site n→ℝ→OldColorSpinBlock)
    (Hp Tp Rp Hd Td Rd:Site n→Site n→ℝ)
    (hH:∀x y τ,‖H x y τ‖≤Hp x y)(hT:∀x y τ,‖T x y τ‖≤Tp x y)
    (hR:∀x y τ,‖R x y τ‖≤Rp x y)
    (hHdiff:∀x y τ,DifferentiableAt ℝ (H x y) τ)
    (hTdiff:∀x y τ,DifferentiableAt ℝ (T x y) τ)
    (hRdiff:∀x y τ,DifferentiableAt ℝ (R x y) τ)
    (hHd:∀x y τ,‖deriv (H x y) τ‖≤Hd x y)
    (hTd:∀x y τ,‖deriv (T x y) τ‖≤Td x y)
    (hRd:∀x y τ,‖deriv (R x y) τ‖≤Rd x y)
    (x y:Site n)(j:ℕ)(mid:Fin (j+1)→Site n)(τ:ℝ):
    DifferentiableAt ℝ (actualOldGroupedBlockChainGerm432 H T R x y j mid) τ∧
    ‖deriv (actualOldGroupedBlockChainGerm432 H T R x y j mid) τ‖≤
      actualOldGroupedStrikeChainPrice432 Hp Tp Rp Hd Td Rd x y j mid:=by
  induction j generalizing H Hp Hd x with
  | zero=>
    simp only [actualOldGroupedBlockChainGerm432,actualOldGroupedStrikeChainPrice432]
    refine ⟨(hHdiff _ _ _).mul (hRdiff _ _ _),?_⟩
    rw [deriv_mul (hHdiff _ _ _) (hRdiff _ _ _)]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (norm_mul_le _ _).trans (mul_le_mul (hHd _ _ _) (hR _ _ _)
        (norm_nonneg _) ((norm_nonneg _).trans (hHd _ _ _)))
    · exact (norm_mul_le _ _).trans (mul_le_mul (hH _ _ _) (hRd _ _ _)
        (norm_nonneg _) ((norm_nonneg _).trans (hH _ _ _)))
  | succ j ih=>
    have hs:=ih T Tp Td hT hTdiff hTd (mid 0) (fun i=>mid i.succ)
    have hp:=actualOldGroupedBlockChainGerm_bound432 T T R Tp Tp Rp hT hT hR
      (mid 0) y j (fun i=>mid i.succ) τ
    simp only [actualOldGroupedBlockChainGerm432,actualOldGroupedStrikeChainPrice432]
    refine ⟨(hHdiff _ _ _).mul hs.1,?_⟩
    rw [deriv_mul (hHdiff _ _ _) hs.1]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (norm_mul_le _ _).trans (mul_le_mul (hHd _ _ _) hp
        (norm_nonneg _) ((norm_nonneg _).trans (hHd _ _ _)))
    · exact (norm_mul_le _ _).trans (mul_le_mul (hH _ _ _) hs.2
        (norm_nonneg _) ((norm_nonneg _).trans (hH _ _ _)))

/-- Actual physical rotor block germs, not generic substitutes.
The true one-link rotation is shared by every ordered factor.
The derivative cap will use these literal functions. -/
def actualOldGroupedRotorH432(U:Config n)(e:Link n)(a:Fin 3)
    (x y:Site n)(τ:ℝ):OldColorSpinBlock:=
  actualOldSiteBlock (wilsonH ((colorRotation e a).flow.move τ U)) x y

def actualOldGroupedRotorT432(k:ℕ)(U:Config n)(e:Link n)(a:Fin 3)
    (x y:Site n)(τ:ℝ):OldColorSpinBlock:=
  actualOldGroupedTBlock k (actualOldGroupedCutoff k) ((colorRotation e a).flow.move τ U) x y

def actualOldGroupedRotorR432(r:ℕ)(U:Config n)(e:Link n)(a:Fin 3)
    (x y:Site n)(τ:ℝ):OldColorSpinBlock:=
  actualOldSiteBlock ((slack (wilsonH ((colorRotation e a).flow.move τ U)))^r) x y

theorem actualOldGroupedTrueRotorChain_eq432 {k:ℕ}
    (U:Config n)(e:Link n)(a:Fin 3)(x y:Site n)(d:ActualOldGroupedSignPath n k)(τ:ℝ):
    actualOldGroupedSignPathCoeff (actualOldGroupedCutoff k) ((colorRotation e a).flow.move τ U) x y d=
      (((signCoeff (actualOldGroupedSignPathDegree d):ℝ):ℂ)/16) •
        actualOldGroupedBlockChainGerm432 (actualOldGroupedRotorH432 U e a)
          (actualOldGroupedRotorT432 k U e a) (actualOldGroupedRotorR432 d.r.val U e a)
          x y d.j d.mid τ:=by
  rw [actualOldGroupedBlockChainGerm_eq432]
  rfl

end
end XuGap.ActualMicroscopicRowsU01
