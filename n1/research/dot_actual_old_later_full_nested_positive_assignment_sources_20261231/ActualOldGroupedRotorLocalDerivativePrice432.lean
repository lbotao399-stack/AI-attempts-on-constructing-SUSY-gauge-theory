import ActualOldGroupedPhysicalRotorProductDerivative432
import ActualOldGroupedHTailGlobalPrice432
import ActualOldGroupedSignCompleteSummability432

/-! Reduce actual complete rotor derivative source to genuine
fixed-physical-block differentiability and row prices. The
common full path price is now explicit one-struck chain and
summable. No full-path derivative envelope supplied as an
independent premise, no derivative through Borel flags. -/
namespace XuGap.ActualMicroscopicRowsU01
open XuGap.ActualFiniteSU2OverlapU01 XuGap.Measured
open scoped BigOperators Matrix Matrix.L2OpNorm
noncomputable section
variable {n:ℕ}[NeZero n]

/-- These are the actual local H, already grouped capped T^k
and finite remainder r<k rotor germs. Original fixed k
derivative bound supplies one row price for each. The block
functions themselves are fixed physical definitions, not
arbitrary chosen scalar coefficients. -/
structure ActualOldGroupedRotorLocalDerivativePrice432
    (k:ℕ)(U:Config n)(e:Link n)(a:Fin 3) where
  Hprice Tprice:Site n→Site n→ℝ
  Rprice:Fin k→Site n→Site n→ℝ
  Hrow Trow Rrow:ℝ
  Hdiff:∀x y τ,DifferentiableAt ℝ (actualOldGroupedRotorH432 U e a x y) τ
  Tdiff:∀x y τ,DifferentiableAt ℝ (actualOldGroupedRotorT432 k U e a x y) τ
  Rdiff:∀r:Fin k,∀x y τ,DifferentiableAt ℝ (actualOldGroupedRotorR432 r.val U e a x y) τ
  Hbound:∀x y τ,‖deriv (actualOldGroupedRotorH432 U e a x y) τ‖≤Hprice x y
  Tbound:∀x y τ,‖deriv (actualOldGroupedRotorT432 k U e a x y) τ‖≤Tprice x y
  Rbound:∀r:Fin k,∀x y τ,‖deriv (actualOldGroupedRotorR432 r.val U e a x y) τ‖≤Rprice r x y
  HrowBound:∀x,∑y,Hprice x y≤Hrow
  TrowBound:∀x,∑y,Tprice x y≤Trow
  RrowBound:∀r:Fin k,∀x,∑y,Rprice r x y≤Rrow
  hrow:0≤Hrow
  trow:0≤Trow
  rrow:0≤Rrow

variable {k:ℕ}(U:Config n)(e:Link n)(a:Fin 3)
variable (P:ActualOldGroupedRotorLocalDerivativePrice432 k U e a)

def actualOldGroupedRotorFullDerivativePrice432(x y:Site n)
    (d:ActualOldFullGroupedDegreeLabel432 n k):ℝ:=
  actualOldGroupedStrikeChainPrice432 actualOldHBlockPrice432
    (actualOldGroupedTCutPrice432 k) (actualOldTailBlockPrice432 d.1.2.val)
    P.Hprice P.Tprice (P.Rprice d.1.2) x y d.1.1 d.2

theorem actualOldGroupedColorSpinEntryNorm432(B:OldColorSpinBlock)(i j:OldFermionFiber):
    ‖B i j‖≤‖B‖:=by
  classical
  let v:=EuclideanSpace.basisFun OldFermionFiber ℂ j
  have hv:‖v‖=1:=(EuclideanSpace.basisFun OldFermionFiber ℂ).orthonormal.norm_eq_one j
  have hA:=Matrix.l2_opNorm_mulVec B v
  have he:‖B i j‖≤‖(EuclideanSpace.equiv OldFermionFiber ℂ).symm
      (B *ᵥ (WithLp.equiv 2 _ v))‖:=by
    simpa [v,Matrix.mulVec,EuclideanSpace.basisFun_apply] using
      (PiLp.norm_apply_le_norm ((EuclideanSpace.equiv OldFermionFiber ℂ).symm
        (B *ᵥ (WithLp.equiv 2 _ v))) i)
  exact he.trans (by simpa [hv] using hA)

theorem actualOldGroupedDEntryCLM_norm432 (B:OldColorSpinBlock)(i j:OldFermionFiber):
    ‖actualOldGroupedDEntryCLM432 i j B‖≤‖B‖:=by
  have hg:‖gradingSpin i.1 i.1‖=1:=by
    fin_cases i.1 <;> norm_num [gradingSpin]
  change ‖(1/2:ℂ)*gradingSpin i.1 i.1*B i j‖≤‖B‖
  rw [norm_mul,norm_mul,hg,show ‖(1/2:ℂ)‖=1/2 by norm_num,mul_one]
  exact (mul_le_of_le_one_left (norm_nonneg _) (by norm_num)).trans
    (actualOldGroupedColorSpinEntryNorm432 B i j)

/-- Actual complete scalar D entry derivative bound. All-real
finite differentiability follows from the actual local receipt;
all unstruck H/T/R budgets are the already direct physical ones.
The native physical hCap is the displayed one-struck price. -/
theorem actualOldGroupedRotorFullDerivative_bound432(x y:Site n)(i j:OldFermionFiber)
    (d:ActualOldFullGroupedDegreeLabel432 n k)(τ:ℝ):
    HasDerivAt (actualOldGroupedRotorEntry432 U e a x y i j d)
      (deriv (actualOldGroupedRotorEntry432 U e a x y i j d) τ) τ∧
      ‖deriv (actualOldGroupedRotorEntry432 U e a x y i j d) τ‖≤
        actualOldGroupedRotorFullDerivativePrice432 U e a P x y d:=by
  let H:=actualOldGroupedRotorH432 U e a
  let T:=actualOldGroupedRotorT432 k U e a
  let R:=actualOldGroupedRotorR432 d.1.2.val U e a
  let g:=actualOldGroupedBlockChainGerm432 H T R x y d.1.1 d.2
  have hg:=actualOldGroupedBlockChainGerm_deriv_bound432 H T R
    actualOldHBlockPrice432 (actualOldGroupedTCutPrice432 k) (actualOldTailBlockPrice432 d.1.2.val)
    P.Hprice P.Tprice (P.Rprice d.1.2)
    (fun x y τ=>actualOldHBlockPrice_bound432 _ _ _)
    (fun x y τ=>actualOldGroupedTCutPrice_bound432 k _ _ _)
    (fun x y τ=>actualOldTailBlockPrice_bound432 d.1.2.val _ _ _)
    P.Hdiff P.Tdiff (P.Rdiff d.1.2) P.Hbound P.Tbound (P.Rbound d.1.2)
    x y d.1.1 d.2 τ
  let c:ℂ:=((signCoeff (actualOldGroupedSignPathDegree
    (actualOldFullGroupedDegreeDecode432 d)):ℝ):ℂ)/16
  have hc:‖c‖≤1:=by
    unfold c
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (XuGap.ActualU1PolarityConvergenceU01.signCoeff_nonneg _)]
    norm_num
    linarith [XuGap.ActualU1PolarityConvergenceU01.signCoeff_le_one
      (actualOldGroupedSignPathDegree (actualOldFullGroupedDegreeDecode432 d))]
  have he:actualOldGroupedRotorEntry432 U e a x y i j d=
      fun τ=>actualOldGroupedDEntryCLM432 i j (c • g τ):=by
    funext τ
    unfold actualOldGroupedRotorEntry432 actualOldTrueGroupedDPathCoeff actualOldGroupedDPathCoeff
    rw [actualOldGroupedTrueRotorChain_eq432]
    rfl
  let L:OldColorSpinBlock→L[ℝ]ℂ:=
    (actualOldGroupedDEntryCLM432 i j).restrictScalars ℝ
  have hd:HasDerivAt (actualOldGroupedRotorEntry432 U e a x y i j d)
      (L (c • deriv g τ)) τ:=by
    rw [he]
    exact L.hasFDerivAt.comp_hasDerivAt τ (hg.1.hasDerivAt.const_smul c)
  refine ⟨by simpa [hd.deriv] using hd,?_⟩
  rw [hd.deriv]
  refine (actualOldGroupedDEntryCLM_norm432 (c • deriv g τ) i j).trans ?_
  rw [norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans hg.2

/-- The whole actual first derivative path budget is summable.
For j grouped factors the actual positive row bound is
Hd a^j R + H j a^{j−1} Td R + H a^j Rd. Sum r<k once.
This is independent of the number of fine lattice sites. -/
theorem actualOldGroupedRotorFullDerivativePrice_summable432
    (hk:0<k)(hBudget:actualOldGroupedBudget432 k<1)(x y:Site n):
    Summable (actualOldGroupedRotorFullDerivativePrice432 U e a P x y):=by
  classical
  let t:=actualOldGroupedBudget432 k
  let h:ℝ:=3^4*156
  let r:=actualOldGroupedTailBudget432 k
  have ht:0<t:=by unfold t actualOldGroupedBudget432; positivity
  have hh:0≤h:=by positivity
  have hr:0≤r:=by unfold r actualOldGroupedTailBudget432; positivity
  have hH:∀x y,0≤actualOldHBlockPrice432 x y:=fun x y=>
    (norm_nonneg _).trans (actualOldHBlockPrice_bound432 U x y)
  have hT:∀x y,0≤actualOldGroupedTCutPrice432 k x y:=fun x y=>
    (norm_nonneg _).trans (actualOldGroupedTCutPrice_bound432 k U x y)
  have hR:∀q:Fin k,∀x y,0≤actualOldTailBlockPrice432 q.val x y:=fun q x y=>
    (norm_nonneg _).trans (actualOldTailBlockPrice_bound432 q.val U x y)
  have hdH:∀x y,0≤P.Hprice x y:=fun x y=>(norm_nonneg _).trans (P.Hbound x y 0)
  have hdT:∀x y,0≤P.Tprice x y:=fun x y=>(norm_nonneg _).trans (P.Tbound x y 0)
  have hdR:∀q x y,0≤P.Rprice q x y:=fun q x y=>(norm_nonneg _).trans (P.Rbound q x y 0)
  let g:=actualOldGroupedRotorFullDerivativePrice432 U e a P x y
  let m:=fun j:ℕ=>P.Hrow*t^j*r+h*(j:ℝ)*t^(j-1)*P.Trow*r+h*t^j*P.Rrow
  have hOne:∀j (q:Fin k),(∑mid:Fin (j+1)→Site n,g ⟨(j,q),mid⟩)≤m j:=by
    intro j q
    have hTail:∀x,∑y,actualOldTailBlockPrice432 q.val x y≤r:=by
      intro x
      refine (actualOldTailBlockPrice_row432 q.val x).trans ?_
      have hl:(q.val:ℝ)≤k:=by exact_mod_cast q.isLt.le
      unfold r actualOldGroupedTailBudget432
      gcongr
    calc
      _≤∑mid:Fin (j+1)→Site n,∑y:Site n,
          actualOldGroupedStrikeChainPrice432 actualOldHBlockPrice432
            (actualOldGroupedTCutPrice432 k) (actualOldTailBlockPrice432 q.val)
            P.Hprice P.Tprice (P.Rprice q) x y j mid:=
        Finset.sum_le_sum fun mid _=>Finset.single_le_sum
          (fun z _=>actualOldGroupedStrikeChainPrice_nonneg432 _ _ _ _ _ _
            hH hT (hR q) hdH hdT (hdR q) x z j mid) (Finset.mem_univ y)
      _≤_:=actualOldGroupedStrikeChainPrice_row432 _ _ _ _ _ _
        hH hT (hR q) hdH hdT (hdR q) h t r P.Hrow P.Trow P.Rrow
        hh ht hr P.hrow P.trow P.rrow actualOldHBlockPrice_row432
        (actualOldGroupedTCutPrice_row432 k) hTail P.HrowBound P.TrowBound (P.RrowBound q) x j
  have hM:Summable m:=by
    have hg:Summable (fun j:ℕ=>t^j):=summable_geometric_of_lt_one ht.le hBudget
    have hj:Summable (fun j:ℕ=>(j:ℝ)*t^j):=summable_pow_mul_geometric_of_norm_lt_one 1
      (by simpa [Real.norm_eq_abs,abs_of_pos ht] using hBudget)
    have hm:∀j:ℕ,(j:ℝ)*t^(j-1)=(1/t)*((j:ℝ)*t^j):=by
      intro j
      cases j with
      | zero=>simp
      | succ j=>simp [pow_succ,ht.ne'] <;> field_simp
    simp_rw [m,hm]
    exact (((hg.mul_left P.Hrow).mul_right r).add
      ((((hj.mul_left (1/t)).mul_left h).mul_right P.Trow).mul_right r)).add
      ((hg.mul_left h).mul_right P.Rrow)
  change Summable g
  apply (actualOldFullGroupedCountEquiv432 (n:=n) k).summable_iff.mpr
  apply (summable_sigma_of_nonneg (fun d=>actualOldGroupedStrikeChainPrice_nonneg432 _ _ _ _ _ _
    hH hT (hR d.2.1) hdH hdT (hdR d.2.1) x y d.1 d.2.2)).2
  refine ⟨fun j=>summable_of_finite _,?_⟩
  simp only [tsum_fintype,Fintype.sum_prod_type]
  exact (hM.mul_left (k:ℝ)).of_nonneg_of_le
    (fun j=>Finset.sum_nonneg fun q _=>Finset.sum_nonneg fun mid _=>
      actualOldGroupedStrikeChainPrice_nonneg432 _ _ _ _ _ _ hH hT (hR q) hdH hdT (hdR q) x y j mid)
    (fun j=>by
      calc
        _≤∑q:Fin k,m j:=Finset.sum_le_sum fun q _=>hOne j q
        _=_:=by simp [nsmul_eq_mul])

/-- Direct actual physical derivative client. No independent
whole path price or derivative interchange premise. Only the
genuine fixed physical local block derivative receipt P and
the actual weak admitted rotor neighborhood remain. -/
theorem actualOldGroupedPhysicalDStrikeRead_fromLocal432
    (hk:0<k)(hBudget:actualOldGroupedBudget432 k<1)
    (x y:Site n)(i j:OldFermionFiber)
    (hAdmit:∀ᶠ τ in 𝓝 (0:ℝ),
      ‖slack (wilsonH ((colorRotation e a).flow.move τ U))‖≤1023/1024 ∧
      ∀v w:Site n,actualOldBlockHSsq
        (actualOldSiteBlock ((slack (wilsonH ((colorRotation e a).flow.move τ U)))^k) v w)
          ≤12*(1023/1024:ℝ)^(2*k)):
    (-1/2:ℂ)*deriv (fun τ=>overlap ((colorRotation e a).flow.move τ U) (x,i) (y,j)) 0=
      ∑' d:ActualOldFullGroupedDegreeLabel432 n k,
        actualOldGroupedDPathStrike (actualOldGroupedCutoff k) U e a x y
          (actualOldFullGroupedDegreeDecode432 d) i j:=
  actualOldGroupedPhysicalDStrikeRead432 hk hBudget U e a x y i j hAdmit
    (actualOldGroupedRotorFullDerivativePrice432 U e a P x y)
    (actualOldGroupedRotorFullDerivativePrice_summable432 U e a P hk hBudget x y)
    (fun d τ=>(actualOldGroupedRotorFullDerivative_bound432 U e a P x y i j d τ).1)
    (fun d τ=>(actualOldGroupedRotorFullDerivative_bound432 U e a P x y i j d τ).2)

end
end XuGap.ActualMicroscopicRowsU01
