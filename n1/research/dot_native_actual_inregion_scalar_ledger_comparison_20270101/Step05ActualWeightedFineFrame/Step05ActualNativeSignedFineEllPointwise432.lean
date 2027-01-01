import Step05ActualNativeSignedFineBasisSupport432
import ActualOldUniformEllWeightedCover432

/-! Actual signed first fine ell read has a pointwise exponential
envelope on the same native parent metric. The old true weighted
lift coefficient and the actual transported first covariant
curvature leaf account for every ordered lift and color. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
open XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeAdditiveAxialCurl851
open scoped BigOperators Matrix
variable (N M:ℕ+)
local instance sEllN:NeZero N.val:=⟨N.ne_zero⟩
local instance sEllM:NeZero M.val:=⟨M.ne_zero⟩
local instance sEllMetric:PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "Y" => RawTopOriginalJointTangent432 N M
local instance sEllDecEq:DecidableEq Y:=Classical.decEq _
set_option maxHeartbeats 600000

theorem rawTopNativeSignedFineEllPointwise432(L:ℕ)(hNM:N.val=L*M.val)
    (cut center:RawTopOrdinaryCoordinate432 N)(h:RawTopOrdinarySignedChannel432)
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)
    (hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (row:ActualOrdinaryRowConstants)(hRow:ActualOldHistUniformRowChoice432 J κmin row)
    (p:Y)(e:Site N.val×HistTwo×Fin 3):
    let η:=actualOldHistUniformContourWidth432 J κmin row/4
    let D:=dist (nativeCenteredParent (m:=M.val) L (rawTopOrdinarySignedNativeSite432 N cut center h e.1))
      (rawTopNativeJointAnchor432 (N:=N) (M:=M) L p)
    Real.exp (η*D)*|rawTopOrdinaryPhysicalFineTaylorE432 N steps row
      (rawTopOrdinarySignedPotential432 N cut center h (rawTopOriginalJointFine432 N M (Pi.single p 1))) e 1|≤
      4*Real.exp (2*η)*(Fintype.card HistTwo:ℝ)*actualOldUniformEllWeightedMass432 J κmin row:=by
  classical
  intro η D
  let U:=rawTopOrdinarySignedPotential432 N cut center h (rawTopOriginalJointFine432 N M (Pi.single p 1))
  let a:=fun x:Site N.val=>nativeCenteredParent (m:=M.val) L (rawTopOrdinarySignedNativeSite432 N cut center h x)
  let b:=rawTopNativeJointAnchor432 (N:=N) (M:=M) L p
  let C:=actualOldUniformEllWeightedMass432 J κmin row
  have hη:0<η:=(actualOldUniformEllWeightedCover432 J steps hA hJ κmin hmin hκ row hRow e.2.1 e.2.1).1
  let f:=fun (z:LiftVector)(q:HistTwo)=>rawTopOriginalEllCoeff432 steps row z e.2.1 q*
    rawTopPhysicalCovFaceCoeff432 U e.1 (canonicalRoute z) (orderedFaceAxis q 0) (orderedFaceAxis q 1) 1 e.2.2
  let v:=fun (z:LiftVector)(q:HistTwo)=>4*Real.exp (2*η)*(Real.exp (η*(actualOrdinaryEllCoverLength432 z:ℝ))*|rawTopOriginalEllCoeff432 steps row z e.2.1 q|)
  have hterm(z:LiftVector)(q:HistTwo):Real.exp (η*D)*|f z q|≤v z q:=by
    let x:=endSigned e.1 (canonicalRoute z)
    let len:ℝ:=(canonicalRoute z).length
    have hlen:len=(actualOrdinaryEllCoverLength432 z:ℝ):=by unfold len;rw [canonicalRoute_length];rfl
    let t:=curl (fun l=>U l e.2.2) x (orderedFaceAxis q 0) (orderedFaceAxis q 1)
    have hf:f z q=rawTopOriginalEllCoeff432 steps row z e.2.1 q*t:=by
      unfold f t x
      rw [rawTopPhysicalCovFaceCoeffOne432]
    have hAbs:|t|≤4:=rawTopNativeSignedFineBasisCurlAbs432 N M cut center h p x _ _ e.2.2
    by_cases hd:D≤len+2
    · have he:Real.exp (η*D)≤Real.exp (2*η)*Real.exp (η*len):=by
        rw [←Real.exp_add]
        apply Real.exp_le_exp.mpr
        nlinarith [mul_le_mul_of_nonneg_left hd hη.le]
      rw [hf,abs_mul]
      unfold v
      rw [←hlen]
      calc
        _≤(Real.exp (2*η)*Real.exp (η*len))*(|rawTopOriginalEllCoeff432 steps row z e.2.1 q| *4):=
          mul_le_mul he (mul_le_mul_of_nonneg_left hAbs (abs_nonneg _)) (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by positivity)
        _=_:=by ring
    · have hDist:=rawTopNativeSignedPhysicalParentPathDist432 N M L hNM cut center h e.1 (canonicalRoute z)
      have ht:=dist_triangle (a e.1) (a x) b
      change dist (a e.1) (a x)≤len at hDist
      have hfar:2<dist (a x) b:=by change ¬dist (a e.1) b≤len+2 at hd;linarith
      have hz:t=0:=rawTopNativeSignedFineBasisCurlZero432 N M L hNM cut center h p x _ _ e.2.2 hfar
      rw [hf,hz,mul_zero,abs_zero,mul_zero]
      unfold v
      positivity
  have hs(q:HistTwo):Summable (fun z:LiftVector=>v z q):=
    ((actualOldUniformEllWeightedCover432 J steps hA hJ κmin hmin hκ row hRow e.2.1 q).2.1).mul_left _
  have hsum:Summable (fun z:LiftVector=>∑q:HistTwo,v z q):=
    (hasSum_sum (s:=Finset.univ) (fun q _=>(hs q).hasSum)).summable
  have htermSum(z:LiftVector):Real.exp (η*D)*|∑q:HistTwo,f z q|≤∑q:HistTwo,v z q:=by
    refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs ..) (Real.exp_pos _).le).trans ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun q _=>hterm z q)
  have hsumF:Summable (fun z:LiftVector=>Real.exp (η*D)*|∑q:HistTwo,f z q|):=
    Summable.of_nonneg_of_le (fun _=>by positivity) htermSum hsum
  have hsumF':Summable (fun z:LiftVector=>∑q:HistTwo,f z q):=by
    apply Summable.of_norm
    have hscale:=hsumF.mul_left (Real.exp (η*D))⁻¹
    simpa only [←mul_assoc,inv_mul_cancel₀ (Real.exp_ne_zero _),one_mul,Real.norm_eq_abs] using hscale
  unfold rawTopOrdinaryPhysicalFineTaylorE432
  change Real.exp (η*D)*|∑'z:LiftVector,∑q:HistTwo,f z q|≤_
  have hAbs:=norm_tsum_le_tsum_norm hsumF'.norm
  refine (mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs] using hAbs) (Real.exp_pos _).le).trans ?_
  rw [←tsum_mul_left]
  refine (hsumF.tsum_le_tsum htermSum hsum).trans ?_
  rw [Summable.tsum_finsetSum (fun q _=>hs q)]
  have hv(q:HistTwo):∑'z:LiftVector,v z q≤4*Real.exp (2*η)*C:=by
    unfold v C
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (actualOldUniformEllWeightedCover432 J steps hA hJ κmin hmin hκ row hRow e.2.1 q).2.2 (by positivity)
  refine (Finset.sum_le_sum (fun q _=>hv q)).trans_eq ?_
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ]
  ring

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeSignedFineEllPointwise432
