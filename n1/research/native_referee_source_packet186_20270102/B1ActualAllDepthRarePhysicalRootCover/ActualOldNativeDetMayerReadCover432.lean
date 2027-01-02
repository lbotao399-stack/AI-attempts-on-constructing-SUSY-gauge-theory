import ActualOldNativeDetPhysicalReadCover432
import ActualOldNativeDetTailIndividualProduct432
import ActualOldNativeRatioMayerEndpointBound432
/-! Actual original determinant tail labels have no held Gaussian endpoint
monomial. Genuine complete physical root half-price gives their optional
Mayer root price directly (and absolute summability), on the same fixed
field/covariance and original support, with no extra Gaussian or phase. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Matrix XuGap.ActualPhysicalWindowResidual851
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
open scoped BigOperators
noncomputable section
variable (N M:ℕ+)(L:ℕ)
local instance b1DetMayerN:NeZero N.val:=⟨N.ne_zero⟩
local instance b1DetMayerM:NeZero M.val:=⟨M.ne_zero⟩
local instance b1DetMayerMetric:PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "Col"=>ActualOldOrdinaryNativeCol432 N
local notation "Label"=>ActualFirstPhysicalDeterminantLabel432 (Link N.val)
local notation "Tail"=>ActualOldNativeDetOriginalTailLabel432 (Link N.val)
theorem actualOldNativeDetOriginalReadSupportNonempty432(b:ℕ)(l:Label):
    (actualOldNativeDetReadSiteSupport432 N M L b l).Nonempty:=by
  have h:∃p:Col,p∈actualFirstPhysicalDeterminantReads432 l:=by
    cases l with
    | localPair e=>exact ⟨(e,0),by change (e,0)∈List.ofFn (fun c:Fin 3=>(e,c));rw [List.mem_ofFn'];exact ⟨0,rfl⟩⟩
    | windowTail ref i x k w=>exact ⟨i,by simp [actualFirstPhysicalDeterminantReads432,actualFirstDeterminantRead432]⟩
    | covarianceTail i k w=>exact ⟨i,by simp [actualFirstPhysicalDeterminantReads432,actualFirstDeterminantRead432]⟩
  obtain ⟨p,hp⟩:=h
  refine ⟨actualOldNativePhysicalColumnAnchor432 N M L p,?_⟩
  apply (actualOldNativeDetReadSiteCover432 N M L b l _).2
  exact ⟨p,hp,by simp [actualOldNativeRatioReadSiteBall432,nativeSupSelf]⟩
theorem actualOldNativeDetMayerReadCover432(A Aflat:Matrix Col Col ℝ)(O Oflat:NativeWindowRoster Col)
    (α C:ℝ)(hα:0≤α)(hC:0≤C)(hC1:C≤1)(b:ℕ)
    (hMass:∀root:NativeSite M.val,
      let f:=fun l:Tail=>if root∈actualOldNativeDetReadSiteSupport432 N M L b l.val then
        Real.sqrt |actualFirstPhysicalDeterminantNegativeLog432 A Aflat O Oflat l.val| *
          Real.exp (α*(actualOldNativeDetReadCenterSet432 N M L l.val).card) else 0
      Summable f∧(∑'l:Tail,f l)≤C):
    ∀root:NativeSite M.val,
      let g:=fun l:Tail=>if root∈actualOldNativeDetReadSiteSupport432 N M L b l.val then
        ‖Complex.exp (-(actualFirstPhysicalDeterminantNegativeLog432 A Aflat O Oflat l.val:ℂ))-1‖*
          Real.exp (α*(actualOldNativeDetReadCenterSet432 N M L l.val).card) else 0
      Summable g∧(∑'l:Tail,g l)≤2*C:=by
  classical
  let F:=actualFirstPhysicalDeterminantNegativeLog432 A Aflat O Oflat
  let price:=fun root:NativeSite M.val=>fun l:Tail=>if root∈actualOldNativeDetReadSiteSupport432 N M L b l.val then
      Real.sqrt |F l.val| *Real.exp (α*(actualOldNativeDetReadCenterSet432 N M L l.val).card) else 0
  have hpos(root:NativeSite M.val)(l:Tail):0≤price root l:=by unfold price;split <;> positivity
  have hSmall(l:Tail):Real.sqrt |F l.val|≤1:=by
    obtain ⟨root,hroot⟩:=actualOldNativeDetOriginalReadSupportNonempty432 N M L b l.val
    have hS:Summable (price root):=(hMass root).1
    have hs:price root l≤∑'p,price root p:=by
      simpa using hS.sum_le_tsum ({l}:Finset Tail) (fun q _=>hpos root q)
    have h1:Real.sqrt |F l.val|≤price root l:=by
      unfold price
      rw [if_pos hroot]
      exact le_mul_of_one_le_right (Real.sqrt_nonneg _) (Real.one_le_exp (by positivity))
    exact (h1.trans (hs.trans (hMass root).2)).trans hC1
  intro root g
  have hS:Summable (price root):=(hMass root).1
  have hg(l:Tail):0≤g l:=by dsimp [g];split <;> positivity
  have hbound(l:Tail):g l≤2*price root l:=by
    by_cases h:root∈actualOldNativeDetReadSiteSupport432 N M L b l.val
    · dsimp [g,price]
      rw [if_pos h,if_pos h]
      have hh:=hSmall l
      have hs:=Real.sq_sqrt (abs_nonneg (F l.val))
      have h1:‖-(F l.val:ℂ)‖≤1:=by rw [norm_neg,Complex.norm_real,Real.norm_eq_abs];nlinarith [Real.sqrt_nonneg |F l.val|]
      have h2:‖Complex.exp (-(F l.val:ℂ))-1‖≤2*Real.sqrt |F l.val|:=by
        refine (Complex.norm_exp_sub_one_le h1).trans ?_
        rw [norm_neg,Complex.norm_real,Real.norm_eq_abs]
        nlinarith [Real.sqrt_nonneg |F l.val|]
      calc
        _≤(2*Real.sqrt |F l.val|)*Real.exp (α*(actualOldNativeDetReadCenterSet432 N M L l.val).card):=
          mul_le_mul_of_nonneg_right h2 (Real.exp_nonneg _)
        _=_:=by ring
    · simp [g,price,h]
  have hh:=Summable.of_nonneg_of_le hg hbound (hS.mul_left 2)
  refine ⟨hh,(hh.tsum_le_tsum hbound (hS.mul_left 2)).trans ?_⟩
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (hMass root).2 (by norm_num)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeDetOriginalReadSupportNonempty432
#print axioms Step17Source.Occupied.Marked.actualOldNativeDetMayerReadCover432
