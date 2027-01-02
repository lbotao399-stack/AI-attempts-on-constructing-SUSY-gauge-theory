import Step05ActualNativeEllPolarizedLiteral432

/-! One fixed numbered external stored link of the original old
ell Taylor tensor. A true transported path can hit it only at one
root per stored occurrence. The full infinite cover is then
summed under its original before-L exponential weighted mass. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851
open scoped BigOperators Matrix.Norms.L2Operator
variable {n m:ℕ}[NeZero n][NeZero m]
local instance ellPinMetric:PseudoMetricSpace (NativeSite m):=nativeCoarseMetric m
local notation "S" => RawTopNativePhysicalJetSlot432 n
local notation "V" => RawTopPhysicalPotential432 n

theorem rawTopNativeEllPolarizedPinnedCap432{k:ℕ}(L:ℕ)(hn:n=L*m)
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)
    (hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (row:ActualOrdinaryRowConstants)(hRow:ActualOldHistUniformRowChoice432 J κmin row)
    (a:HistTwo)(c:Fin 3)(s:Fin k)(q0:S):
    let η:=actualOldHistUniformContourWidth432 J κmin row/4
    let ρ:=rawTopNativeJetAbsorbRate432 η k
    let BP:=rawTopNativeJetTensorCap432 k c*rawTopNativeJetPolyCap432 k η*Real.exp (2*η)
    (∑x:Site n,∑v:(Fin k→S),if v s=q0 then
      rawTopNativeEllPolarizedWeight432 (m:=m) L ρ x v*
      |rawTopNativeEllPolarizedTensor432 steps row a c x v| else 0)≤
      BP*(Fintype.card HistTwo:ℝ)*actualOldUniformEllWeightedMass432 J κmin row:=by
  classical
  intro η ρ BP
  let C:=fun z:HistTwo×LiftVector=>rawTopOriginalEllCoeff432 steps row z.2 a z.1
  let A:=fun z:HistTwo×LiftVector=>Real.exp (η*(actualOrdinaryEllCoverLength432 z.2:ℝ))*|C z|
  let X:=Site n×(Fin k→S)
  let f:=fun z:HistTwo×LiftVector=>fun p:X=>rawTopNativeEllPolarizedCover432 steps row a c p.1 p.2 z
  let w:=fun p:X=>if p.2 s=q0 then rawTopNativeEllPolarizedWeight432 (m:=m) L ρ p.1 p.2 else 0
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
  have hw(p:X):0≤w p:=by unfold w rawTopNativeEllPolarizedWeight432;split <;> positivity
  have hCap(z:HistTwo×LiftVector):∑p:X,w p*|f z p|≤BP*A z:=by
    have h:=(rawTopNativePhysicalCovPolarAbsorbedMass432 (k:=k) L hn η hη (canonicalRoute z.2)
      (orderedFaceAxis z.1 0) (orderedFaceAxis z.1 1) c).2 s q0
    have hz:(canonicalRoute z.2).length=actualOrdinaryEllCoverLength432 z.2:=by rw [canonicalRoute_length];rfl
    rw [hz] at h
    rw [Fintype.sum_prod_type]
    unfold w f rawTopNativeEllPolarizedCover432 A
    simp only [abs_mul,ite_mul,zero_mul]
    calc
      _=|C z| *(∑x:Site n,∑v:Fin k→S,if v s=q0 then
        |rawTopNativePhysicalPolarized432
          (fun A:V=>rawTopPhysicalCovFaceCoeff432 A x (canonicalRoute z.2)
            (orderedFaceAxis z.1 0) (orderedFaceAxis z.1 1) k c)
          (fun t=>rawTopNativePhysicalJetBasis432 (v t))| *
          rawTopNativeEllPolarizedWeight432 (m:=m) L ρ x v else 0):=by
            simp_rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro x _
            apply Finset.sum_congr rfl
            intro v _
            split <;> simp [C] <;> ring
      _≤|C z| *(BP*Real.exp (η*(actualOrdinaryEllCoverLength432 z.2:ℝ))):=
        mul_le_mul_of_nonneg_left h (abs_nonneg _)
      _=_:=by ring
  have hf(p:X):Summable (fun z=>|f z p|):=by
    apply Summable.of_nonneg_of_le (fun z=>abs_nonneg _) _ (hSum.mul_left BP)
    intro z
    have h:=(rawTopNativePhysicalCovPolarAbsorbedMass432 (k:=k) L hn η hη (canonicalRoute z.2)
      (orderedFaceAxis z.1 0) (orderedFaceAxis z.1 1) c).1 p.1
    have hz:(canonicalRoute z.2).length=actualOrdinaryEllCoverLength432 z.2:=by rw [canonicalRoute_length];rfl
    rw [hz] at h
    have hw1:1≤rawTopNativeEllPolarizedWeight432 (m:=m) L ρ p.1 p.2:=by
      unfold rawTopNativeEllPolarizedWeight432
      calc
        (1:ℝ)=∏_t:Fin k,(1:ℝ):=by simp
        _≤_:=Finset.prod_le_prod (fun t _=>by norm_num) (fun t _=>Real.one_le_exp (mul_nonneg hρ dist_nonneg))
    let P:=fun v:Fin k→S=>|rawTopNativePhysicalPolarized432
      (fun A:V=>rawTopPhysicalCovFaceCoeff432 A p.1 (canonicalRoute z.2)
        (orderedFaceAxis z.1 0) (orderedFaceAxis z.1 1) k c)
      (fun t=>rawTopNativePhysicalJetBasis432 (v t))| *
      rawTopNativeEllPolarizedWeight432 (m:=m) L ρ p.1 v
    calc
      _≤|C z| *P p.2:=by
        unfold f rawTopNativeEllPolarizedCover432 C P
        rw [abs_mul]
        gcongr
        exact le_mul_of_one_le_right (abs_nonneg _) hw1
      _≤|C z| *(∑v:Fin k→S,P v):=mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (fun v _=>by unfold P rawTopNativeEllPolarizedWeight432;positivity) (Finset.mem_univ p.2)) (abs_nonneg _)
      _≤|C z| *(BP*Real.exp (η*(actualOrdinaryEllCoverLength432 z.2:ℝ))):=
        mul_le_mul_of_nonneg_left h (abs_nonneg _)
      _=_:=by unfold A;ring
  have h:=rawTopNativeWeightedTensorTsum432 f w (fun z=>BP*A z) hw (hSum.mul_left BP)
    (fun z=>mul_nonneg hBP (hA0 z)) hf hCap
  have hh:(∑p:X,w p*|∑'z,f z p|)≤BP*((Fintype.card HistTwo:ℝ)*actualOldUniformEllWeightedMass432 J κmin row):=
    h.trans (by rw [tsum_mul_left];exact mul_le_mul_of_nonneg_left hMass hBP)
  rw [Fintype.sum_prod_type] at hh
  simpa only [w,f,rawTopNativeEllPolarizedTensor432,ite_mul,zero_mul,mul_assoc] using hh
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeEllPolarizedPinnedCap432
