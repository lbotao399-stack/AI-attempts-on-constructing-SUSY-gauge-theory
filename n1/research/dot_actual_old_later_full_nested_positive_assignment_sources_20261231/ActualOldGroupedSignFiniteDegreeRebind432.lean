import ActualOldE1E2GroupedBarePathRoster
import Mathlib.Algebra.BigOperators.Fin

/-! Exact finite block multiplication of the original OLD
polar-sign grouped path bank, BEFORE passing to its countable
derived path series. All actual intermediate sites remain
numbered. On the original complete admitted block cap the
radial extension is the actual T^k, so grouping does not
replace the physical D. Derivative and summability of the
COMPLETE countable path bank remain independent receipts. -/
namespace XuGap.ActualMicroscopicRowsU01
open XuGap.ActualFiniteSU2OverlapU01
open scoped BigOperators Matrix
noncomputable section
variable {n:ℕ}[NeZero n]

def actualOldSiteSequenceHead432 (j:ℕ):
    (Fin (j+1)→Site n)≃(Site n×(Fin j→Site n)) where
  toFun f:=(f 0,fun i=>f i.succ)
  invFun p:=Fin.cons p.1 p.2
  left_inv f:=by
    funext i
    refine Fin.cases ?_ (fun j=>?_) i <;> simp
  right_inv p:=by
    obtain ⟨x,f⟩:=p
    simp

/-- Matrix product along the TRUE original block sequence:
one H, j copies of T^k (or the admitted grouped extension),
one remainder T^r. Here T is already the full grouped block
operator in the actual site×spin×color indexing. -/
def actualOldSiteBlockChain432
    (H T R:Op n)(x y:Site n)(j:ℕ)(mid:Fin (j+1)→Site n):OldColorSpinBlock:=
  actualOldSiteBlock H x (mid 0)*
    (List.ofFn fun i:Fin j=>actualOldSiteBlock T (mid i.castSucc) (mid i.succ)).prod*
    actualOldSiteBlock R (mid (Fin.last j)) y

theorem actualOldSiteBlockChain_cons432
    (H T R:Op n)(x y a:Site n)(j:ℕ)(mid:Fin (j+1)→Site n):
    actualOldSiteBlockChain432 H T R x y (j+1) (Fin.cons a mid)=
      actualOldSiteBlock H x a * actualOldSiteBlockChain432 T T R a y j mid:=by
  unfold actualOldSiteBlockChain432
  rw [List.ofFn_succ]
  simp only [Fin.cons_zero,Fin.cons_succ,List.prod_cons]
  -- The original adjacent pair labels i.castSucc/i.succ are
  -- unchanged after removing the first site.
  congr 1 <;> simp [mul_assoc]

/-- Sum over every original finite intermediate site label.
No matrix entry is split into scalar subpaths before the
actual grouped radial cutoff is applied. -/
theorem actualOldSiteBlockChain_sum432
    (H T R:Op n)(x y:Site n)(j:ℕ):
    (∑mid:Fin (j+1)→Site n,actualOldSiteBlockChain432 H T R x y j mid)=
      actualOldSiteBlock (H*T^j*R) x y:=by
  classical
  induction j generalizing H x with
  | zero=>
    let e:(Fin 1→Site n)≃Site n:=Equiv.funUnique _ _
    rw [←e.symm.sum_comp]
    simp [actualOldSiteBlockChain432,e,actualOldSiteBlockMul]
  | succ j ih=>
    let e:=actualOldSiteSequenceHead432 (n:=n) (j+1)
    rw [←e.symm.sum_comp,Fintype.sum_prod_type]
    simp only [e,actualOldSiteSequenceHead432,Equiv.coe_fn_symm_mk,
      actualOldSiteBlockChain_cons432,←Finset.mul_sum]
    simp_rw [ih T]
    rw [←actualOldSiteBlockMul]
    congr 2
    rw [pow_succ',mul_assoc,mul_assoc]

/-- Literal admitted original grouped sign term at fixed j,r.
Each (j,r,mid) keeps its actual physical complete read roster.
Finite summation only eliminates intermediate sites for the
algebraic comparison with the native full block polynomial. -/
theorem actualOldGroupedFixedDegree_sum432 {k:ℕ}
    (U:Config n)(x y:Site n)(j:ℕ)(r:Fin k)
    (hBall:∀a b:Site n,
      actualOldBlockHSsq (actualOldSiteBlock ((slack (wilsonH U))^k) a b)≤
        12*(1023/1024:ℝ)^(2*k)):
    (∑mid:Fin (j+1)→Site n,
      actualOldGroupedSignPathCoeff (actualOldGroupedCutoff k) U x y ⟨j,r,mid⟩)=
      (((signCoeff (j*k+r.val):ℝ):ℂ)/16) •
        actualOldSiteBlock (wilsonH U*(slack (wilsonH U))^(j*k+r.val)) x y:=by
  classical
  have hterm:∀mid:Fin (j+1)→Site n,
      actualOldGroupedSignPathCoeff (actualOldGroupedCutoff k) U x y
        (⟨j,r,mid⟩:ActualOldGroupedSignPath n k)=
      (((signCoeff (j*k+r.val):ℝ):ℂ)/16) •
        actualOldSiteBlockChain432 (wilsonH U) ((slack (wilsonH U))^k)
          ((slack (wilsonH U))^r.val) x y j mid:=by
    intro mid
    unfold actualOldGroupedSignPathCoeff actualOldGroupedSignPathDegree actualOldSiteBlockChain432
    simp_rw [actualOldGroupedTBlockOnBall _ _ _ _ (hBall _ _)]
  simp_rw [hterm]
  rw [←Finset.smul_sum,actualOldSiteBlockChain_sum432]
  congr 2
  rw [←pow_mul,Nat.mul_comm k j,mul_assoc,←pow_add]

/-- Exact degree indexing of the actual native sign series:
each n is split into j full blocks and one r<k. This does
not itself permit any rearrangement of conditionally
summable individual path values. -/
def actualOldDegreeBlockEquiv432 (k:ℕ)(hk:0<k):ℕ≃(ℕ×Fin k) where
  toFun n:=(n/k,⟨n%k,Nat.mod_lt n hk⟩)
  invFun p:=p.1*k+p.2.val
  left_inv n:=by
    simpa [Nat.mul_comm,Nat.add_comm] using Nat.mod_add_div n k
  right_inv p:=by
    obtain ⟨j,r⟩:=p
    apply Prod.ext
    · simp [Nat.add_comm,Nat.mul_comm,Nat.add_mul_div_left hk,Nat.div_eq_of_lt r.isLt]
    · apply Fin.ext
      simp [Nat.add_mod,Nat.mul_mod_right,Nat.mod_eq_of_lt r.isLt]

end
end XuGap.ActualMicroscopicRowsU01
