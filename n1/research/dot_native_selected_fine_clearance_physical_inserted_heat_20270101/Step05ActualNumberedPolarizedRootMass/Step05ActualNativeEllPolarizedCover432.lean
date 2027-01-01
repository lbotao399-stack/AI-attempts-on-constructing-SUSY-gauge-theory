import Step05ActualNativeJetRootAbsorption432
import Step05ActualNativeWeightedTensorTsum432
import Step05ActualNativeRadialEllUniformSeries432

/-! The original old-history physical ell coefficient, with each
literal transported face tensor polarized on numbered stored links.
The absolute rooted and pinned budget is supplied by the original
before-L weighted ell mass, not an independently chosen bank. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
open XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators Matrix.Norms.L2Operator
variable {n m:ℕ}[NeZero n][NeZero m]
local instance ellPolarMetric:PseudoMetricSpace (NativeSite m):=nativeCoarseMetric m
local notation "S" => RawTopNativePhysicalJetSlot432 n
local notation "V" => RawTopPhysicalPotential432 n

def rawTopNativeEllPolarizedCover432{k:ℕ}
    (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (a:HistTwo)(c:Fin 3)(x:Site n)(v:Fin k→S)(z:HistTwo×LiftVector):ℝ:=
  rawTopOriginalEllCoeff432 steps row z.2 a z.1*
    rawTopNativePhysicalPolarized432
      (fun A:V=>rawTopPhysicalCovFaceCoeff432 A x (canonicalRoute z.2)
        (orderedFaceAxis z.1 0) (orderedFaceAxis z.1 1) k c)
      (fun t=>rawTopNativePhysicalJetBasis432 (v t))

def rawTopNativeEllPolarizedTensor432{k:ℕ}
    (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (a:HistTwo)(c:Fin 3)(x:Site n)(v:Fin k→S):ℝ:=
  ∑'z:HistTwo×LiftVector,rawTopNativeEllPolarizedCover432 steps row a c x v z

def rawTopNativeEllPolarizedWeight432{k:ℕ}(L:ℕ)(ρ:ℝ)(x:Site n)(v:Fin k→S):ℝ:=
  ∏t:Fin k,Real.exp (ρ*dist (nativeCenteredParent (m:=m) L x)
      (nativeCenteredParent (m:=m) L (v t).1.1))

theorem rawTopNativeEllPolarizedRootCap432{k:ℕ}(L:ℕ)(hn:n=L*m)
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)
    (hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (row:ActualOrdinaryRowConstants)(hRow:ActualOldHistUniformRowChoice432 J κmin row)
    (a:HistTwo)(c:Fin 3)(x:Site n):
    let η:=actualOldHistUniformContourWidth432 J κmin row/4
    let ρ:=rawTopNativeJetAbsorbRate432 η k
    let BP:=rawTopNativeJetTensorCap432 k c*rawTopNativeJetPolyCap432 k η*Real.exp (2*η)
    ∑v:(Fin k→S),rawTopNativeEllPolarizedWeight432 (m:=m) L ρ x v*
      |rawTopNativeEllPolarizedTensor432 steps row a c x v|≤
      BP*(Fintype.card HistTwo:ℝ)*actualOldUniformEllWeightedMass432 J κmin row:=by
  classical
  intro η ρ BP
  let C:=fun z:HistTwo×LiftVector=>rawTopOriginalEllCoeff432 steps row z.2 a z.1
  let A:=fun z:HistTwo×LiftVector=>Real.exp (η*(actualOrdinaryEllCoverLength432 z.2:ℝ))*|C z|
  let f:=fun z:HistTwo×LiftVector=>fun v:Fin k→S=>rawTopNativeEllPolarizedCover432 steps row a c x v z
  let w:=fun v:Fin k→S=>rawTopNativeEllPolarizedWeight432 (m:=m) L ρ x v
  have hη:0<η:=(actualOldUniformEllWeightedCover432 J steps hA hJ κmin hmin hκ row hRow a a).1
  have hρ:0≤ρ:=by unfold ρ rawTopNativeJetAbsorbRate432;positivity
  have hBP:0≤BP:=by unfold BP rawTopNativeJetTensorCap432 rawTopNativeJetPolyCap432 rawTopNativePhysicalJetColorCap432;positivity
  have hA0(z:HistTwo×LiftVector):0≤A z:=by unfold A;positivity
  have hAs(q:HistTwo):Summable (fun z:LiftVector=>A (q,z)):=by
    simpa [A,C,η,rawTopOriginalLiteralEllCoeffEq432] using
      (actualOldUniformEllWeightedCover432 J steps hA hJ κmin hmin hκ row hRow a q).2.1
  have hSum:Summable A:=(summable_prod_of_nonneg hA0).mpr ⟨hAs,(hasSum_fintype _).summable⟩
  have hMass:(∑'z:HistTwo×LiftVector,A z)≤(Fintype.card HistTwo:ℝ)*actualOldUniformEllWeightedMass432 J κmin row:=by
    rw [hSum.tsum_prod,tsum_fintype]
    calc
      _≤∑q:HistTwo,actualOldUniformEllWeightedMass432 J κmin row:=by
        apply Finset.sum_le_sum
        intro q _
        simpa [A,C,η,rawTopOriginalLiteralEllCoeffEq432] using
          (actualOldUniformEllWeightedCover432 J steps hA hJ κmin hmin hκ row hRow a q).2.2
      _=_:=by simp
  have hw(v:Fin k→S):1≤w v:=by
    unfold w rawTopNativeEllPolarizedWeight432
    calc
      (1:ℝ)=∏_t:Fin k,(1:ℝ):=by simp
      _≤_:=Finset.prod_le_prod (fun t _=>by norm_num) (fun t _=>Real.one_le_exp (mul_nonneg hρ dist_nonneg))
  have hCap(z:HistTwo×LiftVector):∑v:(Fin k→S),w v*|f z v|≤BP*A z:=by
    have h:= (rawTopNativePhysicalCovPolarAbsorbedMass432 (k:=k) L hn η hη (canonicalRoute z.2)
      (orderedFaceAxis z.1 0) (orderedFaceAxis z.1 1) c).1 x
    have hz:(canonicalRoute z.2).length=actualOrdinaryEllCoverLength432 z.2:=by rw [canonicalRoute_length];rfl
    rw [hz] at h
    change _≤_
    unfold f w rawTopNativeEllPolarizedCover432 A
    simp only [abs_mul]
    calc
      _=|C z| *(∑v:Fin k→S,|rawTopNativePhysicalPolarized432
        (fun A:V=>rawTopPhysicalCovFaceCoeff432 A x (canonicalRoute z.2)
          (orderedFaceAxis z.1 0) (orderedFaceAxis z.1 1) k c)
        (fun t=>rawTopNativePhysicalJetBasis432 (v t))| *
        rawTopNativeEllPolarizedWeight432 (m:=m) L ρ x v):=by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun v _=>by unfold C;ring)
      _≤|C z| *(BP*Real.exp (η*(actualOrdinaryEllCoverLength432 z.2:ℝ))):=
        mul_le_mul_of_nonneg_left h (abs_nonneg _)
      _=_:=by ring
  have hf(v:Fin k→S):Summable (fun z=>|f z v|):=
    Summable.of_nonneg_of_le (fun z=>abs_nonneg _) (fun z=>by
      calc
        _≤w v*|f z v|:=by nlinarith [mul_nonneg (sub_nonneg.mpr (hw v)) (abs_nonneg (f z v))]
        _≤∑u:Fin k→S,w u*|f z u|:=Finset.single_le_sum
          (fun u _=>mul_nonneg (le_trans (by norm_num) (hw u)) (abs_nonneg _)) (Finset.mem_univ v)
        _≤BP*A z:=hCap z) (hSum.mul_left BP)
  exact (rawTopNativeWeightedTensorTsum432 f w (fun z=>BP*A z)
    (fun v=>le_trans (by norm_num) (hw v)) (hSum.mul_left BP)
    (fun z=>mul_nonneg hBP (hA0 z)) hf hCap).trans (by
      rw [tsum_mul_left]
      exact (mul_le_mul_of_nonneg_left hMass hBP).trans_eq (by ring))

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeEllPolarizedRootCap432
