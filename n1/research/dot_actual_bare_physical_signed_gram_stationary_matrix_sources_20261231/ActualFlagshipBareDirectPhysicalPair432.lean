import ActualPhysicalSignedSiteEquiv432
import ActualOrdinaryPhysicalCrossFiberInner432

/-! Actual full physical bare direct-row sesquilinear pair on
a true coarse/alias pair of modes. Exact shared site sum and
384 signed channels. The measured prior fit is untouched. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators Matrix
variable {N M:ℕ+}

def actualFlagshipBareDirectPhysicalPair432
    (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (center:Paper.Lattice N)(A B:actualPhysicalComplexPotential432 N):ℂ:=
  ∑h:ActualOrdinaryStationaryChannel,∑x:Paper.Lattice N,∑c:Fin 3,∑r:HistDoubledTwo,
    star (actualFlagshipBareComplexDirectRow432 steps row center h A x r c)*
      actualFlagshipBareComplexDirectRow432 steps row center h B x r c

def actualPhysicalFinePotentialWave432 (step:ActualOrdinaryHistoryStep)
    (a:HistAlias M.val)(l:HistAlias step.L)(u:Fin 4×Fin 3→ℂ):actualPhysicalComplexPotential432 N:=
  fun e=>actualA0AllFineWave432 step a l e.1.1*u (e.1.2,e.2)

theorem actualPhysicalScaledPairFactor432 {X K:Type}[Fintype X][Fintype K]
    (s:ℂ)(w z:X→ℂ)(u v:K→ℂ):
    (∑x:X,∑k:K,star (s*w x*u k)*(s*z x*v k))=
      (star s*s)*(∑x:X,star (w x)*z x)*(∑k:K,star (u k)*v k):=by
  simp_rw [map_mul]
  calc
    _=∑x:X,(star s*s)*(star (w x)*z x)*(∑k:K,star (u k)*v k):=by
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring
    _=_:=by
      rw [←Finset.sum_mul,←Finset.mul_sum]

theorem actualPhysicalChannelScaleNorm432:
    star (actualOrdinaryStationaryChannelScale:ℂ)*(actualOrdinaryStationaryChannelScale:ℂ)=
      (1/384:ℂ):=by
  rw [Complex.conj_ofReal,←Complex.ofReal_mul,←pow_two,actualOrdinaryStationaryChannelScale_sq]
  norm_num

theorem actualFlagshipBareDirectPairOnFineModes432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)
    (hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (row:ActualOrdinaryRowConstants)(hRow:ActualBareUniformRowChoice432 J κmin row)
    (step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)(hodd:step.L%2=1)
    (a b:HistAlias M.val)(l k:HistAlias step.L)(u v:Fin 4×Fin 3→ℂ):
    let m:=actualA0FineMeshIndex432 M step (actualPhysicalCenteredMeshIndex432 M a) l
    let p:=fun i=>(actualPhysicalMeshMomentum432 N m i:ℂ)
    let c0:ℤ:=(((step.L-1)/2:ℕ):ℤ)
    actualFlagshipBareDirectPhysicalPair432 steps row (fun _=>(c0:ZMod N.val))
      (actualPhysicalFinePotentialWave432 step a l u)
      (actualPhysicalFinePotentialWave432 step b k v)=
      if (a,l)=(b,k) then (M.val:ℂ)^4*(step.L:ℂ)^4*
        ∑c:Fin 3,actualHistorySixFaceGram432 (actualOrdinaryBareDiagonalHistory432 steps) p
          (fun i=>u (i,c)) (fun i=>v (i,c))
        else 0:=by
  dsimp only
  let S:=actualOrdinaryBareDiagonalHistory432 steps
  let m:=actualA0FineMeshIndex432 M step (actualPhysicalCenteredMeshIndex432 M a) l
  let n:=actualA0FineMeshIndex432 M step (actualPhysicalCenteredMeshIndex432 M b) k
  let p:=fun i=>(actualPhysicalMeshMomentum432 N m i:ℂ)
  let q:=fun i=>(actualPhysicalMeshMomentum432 N n i:ℂ)
  let c0:ℤ:=(((step.L-1)/2:ℕ):ℤ)
  let s:ℂ:=actualOrdinaryStationaryChannelScale
  let A:=actualPhysicalFinePotentialWave432 (N:=N) (M:=M) step a l u
  let B:=actualPhysicalFinePotentialWave432 (N:=N) (M:=M) step b k v
  have hm:actualPhysicalMeshMomentum432 N m∈physicalMomentumBox:=
    actualA0FineMeshInBox432 step hNM hodd (actualPhysicalCenteredMeshIndex432 M a)
      (actualPhysicalCenteredMeshInBox432 M a) l
  have hn:actualPhysicalMeshMomentum432 N n∈physicalMomentumBox:=
    actualA0FineMeshInBox432 step hNM hodd (actualPhysicalCenteredMeshIndex432 M b)
      (actualPhysicalCenteredMeshInBox432 M b) k
  have hOdd:∀s∈steps,s.L%2=1:=fun t ht=>(actualHistAdmissionWidths432 J steps hA t ht).1
  have hSite(h:ActualOrdinaryStationaryChannel):
      (∑x:Paper.Lattice N,star (actualPhysicalCenteredMeshWave432 N
        (actualPhysicalSignedMeshIndex432 h m) c0 x)*
        actualPhysicalCenteredMeshWave432 N (actualPhysicalSignedMeshIndex432 h n) c0 x)=
        if (a,l)=(b,k) then (M.val:ℂ)^4*(step.L:ℂ)^4 else 0:=by
    rw [actualPhysicalSignedMeshInner432]
    simp_rw [mul_comm (star (actualPhysicalCenteredMeshWave432 N m c0 _))]
    have he:=actualA0CrossFiberFineInner432 step hNM hodd b a k l
    simp [actualA0AllFineWave432,m,n,c0,eq_comm] at he ⊢
    exact he
  have hPair(h:ActualOrdinaryStationaryChannel):
      (∑x:Paper.Lattice N,∑c:Fin 3,∑r:HistDoubledTwo,
        star (actualFlagshipBareComplexDirectRow432 steps row (fun _=>(c0:ZMod N.val)) h A x r c)*
          actualFlagshipBareComplexDirectRow432 steps row (fun _=>(c0:ZMod N.val)) h B x r c)=
        (1/384:ℂ)*(if (a,l)=(b,k) then (M.val:ℂ)^4*(step.L:ℂ)^4 else 0)*
        ∑c:Fin 3,∑r:HistDoubledTwo,
          star (actualPositiveCurvatureAmplitude432 S row (actualHistorySignedMomentum432 h p)
            (actualSignedMomentumAmplitude432 h p (fun i=>u (i,c))) r)*
          actualPositiveCurvatureAmplitude432 S row (actualHistorySignedMomentum432 h q)
            (actualSignedMomentumAmplitude432 h q (fun i=>v (i,c))) r:=by
    unfold A B actualPhysicalFinePotentialWave432 actualA0AllFineWave432
    simp_rw [actualFlagshipBareComplexDirectMesh432 J steps hA hJ κmin hmin hκ row hRow m c0 hm,
      actualFlagshipBareComplexDirectMesh432 J steps hA hJ κmin hmin hκ row hRow n c0 hn]
    rw [←Fintype.sum_prod_type,actualPhysicalScaledPairFactor432,
      actualPhysicalChannelScaleNorm432,hSite, Fintype.sum_prod_type]
  unfold actualFlagshipBareDirectPhysicalPair432
  change (∑h:ActualOrdinaryStationaryChannel,∑x:Paper.Lattice N,∑c:Fin 3,∑r:HistDoubledTwo,
    star (actualFlagshipBareComplexDirectRow432 steps row (fun _=>(c0:ZMod N.val)) h A x r c)*
      actualFlagshipBareComplexDirectRow432 steps row (fun _=>(c0:ZMod N.val)) h B x r c)=_
  simp_rw [hPair]
  by_cases he:(a,l)=(b,k)
  · have hab:=congrArg Prod.fst he
    have hlk:=congrArg Prod.snd he
    subst b; subst k
    simp only [if_pos rfl]
    have hG(h:ActualOrdinaryStationaryChannel)(c:Fin 3):
        (∑r:HistDoubledTwo,
          star (actualPositiveCurvatureAmplitude432 S row (actualHistorySignedMomentum432 h p)
            (actualSignedMomentumAmplitude432 h p (fun i=>u (i,c))) r)*
          actualPositiveCurvatureAmplitude432 S row (actualHistorySignedMomentum432 h p)
            (actualSignedMomentumAmplitude432 h p (fun i=>v (i,c))) r)=
        actualHistorySixFaceGram432 S p (fun i=>u (i,c)) (fun i=>v (i,c)):=by
      have hp:actualHistorySignedMomentum432 h p∈actualHistoryRealCompact432 (3*Real.pi/2):=by
        rw [←actualSignedPhysicalMeshMomentum432]
        have hBox:=actualSignedPhysicalMeshInBox432 m h hm
        refine ⟨actualPhysicalMeshMomentum432 N (actualPhysicalSignedMeshIndex432 h m),?_,rfl⟩
        constructor
        · intro i; linarith [(hBox i).1,Real.pi_pos]
        · intro i; linarith [(hBox i).2,Real.pi_pos]
      rw [actualOrdinaryBarePositiveAmplitudeGram432 J steps hA hJ κmin hmin hκ row hRow _ hp]
      exact actualHistorySignedSixFaceGram432 S h
        (actualHistorySignedSplitFold432 _ steps h (actualBareSignedSplit432 h) hOdd)
        p (by intro i; simp [p]) _ _
    simp_rw [hG]
    simp [actualOrdinaryStationaryChannel_card,nsmul_eq_mul] <;> ring
  · simp [he]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFlagshipBareDirectPairOnFineModes432
