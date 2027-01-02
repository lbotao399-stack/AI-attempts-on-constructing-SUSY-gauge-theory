import Step05ActualNativeP2ActualFamily432
import Step05ActualNativeSignedLinearBasisLiftRead432
import Step05ActualNativeNoiseBasisLineLimit432
import Step05ActualNativeFineP3P4PhysicalLimit432
import Step05ActualNativeFineCenterLifted432
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualReplicaPlaquette851 XuGap.ActualRepairCompatiblePair851
open scoped Matrix BigOperators Topology
open Filter
set_option maxHeartbeats 3000000
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
variable (step:ActualOrdinaryHistoryStep)
local notation "NF" n=>rawTopNativeExpandFine432 step n
local notation "MC" n=>rawTopNativeExpandCoarse432 n
local instance p2NoiseLimitN(n:ℕ):NeZero (NF n).val:=⟨(NF n).ne_zero⟩
local instance p2NoiseLimitM(n:ℕ):NeZero (MC n).val:=⟨(MC n).ne_zero⟩
local instance p2NoiseLimitDecEq(n:ℕ):DecidableEq (RawTopNativeJointExpand432 step n):=Classical.decEq _
local instance p2NoiseLimitDraw:Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (D:∀n:ℕ,RawTopNativeX0ExpansionData432 (I:=I) (TagA:=TagA) (TagB:=TagB) step n)
variable (δF δQ Cn rad:ℝ)
variable (a:∀n:ℕ,Site (MC n).val→TagA)(b:∀n:ℕ,Link (MC n).val→TagB)
variable (hδQ:δQ≤1)
variable (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)(cut:LiftVector)
variable (hcap:∀i j:HistTwo,Summable (fun z:LiftVector=>|rawTopOriginalEllCoeff432 steps row z i j|))
local notation "C"=>rawTopNativeP2ExpansionMatrix432 step D δF δQ Cn rad a b hδQ steps row cut hcap
local notation "center"=>rawTopNativeP2ExpansionCenterLift432 step
local notation "cutF"=>rawTopNativeP2ExpansionCut432 step cut
local notation "centerF"=>rawTopNativeP2ExpansionCenter432 step
local notation "Draw"=>Fin step.J→Fin 4→Fin step.L

theorem rawTopNativeP2ActualNoiseRowExpandingCauchy432
    (hδ:0<δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)(hQpos:0<δQ)(K:ℕ)
    (hCert:∀ᶠ n:ℕ in atTop,RawTopNativeX0ExpansionCert432 step δF δQ Cn rad n (D n) K)
    (x y:LiftVector)(j:Fin 4)(c:Fin 3)(s:RawTopBlochSlot432 step.L)(d:Fin 3):
    CauchySeq (rawTopNativeP2RowJointExpandEntry432 step cutF centerF C x y (.inr (j,c)) s d):=by
  classical
  let A:=Real.sqrt step.κ
  cases s with
  | inl s=>
    rcases s with ⟨r,k⟩
    let q:RawTopNativeLiftedJetSlot432:=((rawTopNativeGaugeLiftedCellCoord432 step.L y r,k),d)
    let z:=fun e:Draw=>rawTopNativeLiftedPathEnd432 (fun t=>(step.L:ℤ)*x t)
      (canonicalRoute (actualFirstVariableOffset step.L step.J e))
    let P:List Step:=List.replicate step.L (.inl j)
    let F:=fun e:Draw=>fun n:ℕ=>sumSigned (fun l=>rawTopNativePhysicalJetBasis432
      (rawTopNativePeriodizeLiftJet432 (n:=(NF n).val) q) l c)
      (rawTopNativePeriodizeLiftSite432 (n:=(NF n).val) (z e)) P
    let W:ℝ:=(Fintype.card Draw:ℝ)⁻¹
    have hF(e:Draw):CauchySeq (F e):=rawTopNativeLiftedBasisPathExpandingCauchy432 step q (z e) P c
    have hSum:=rawTopNativeRealCauchyFiniteSum432 F hF
    have hMean:=rawTopNativeRealCauchyMul432 _ _ (rawTopNativeRealCauchyConst432 W) hSum
    have hPrice:=rawTopNativeRealCauchyMul432 _ _ (rawTopNativeRealCauchyConst432 A) hMean
    have he:∀ᶠ n in atTop,rawTopNativeP2RowJointExpandEntry432 step cutF centerF C x y (.inr (j,c)) (.inl (r,k)) d n=
       A*(W*∑e:Draw,F e n):=by
      filter_upwards [hCert] with n hn
      obtain ⟨ψ,hψ0,hψ,he⟩:=hn.center
      let e:Link (MC n).val:=(rawTopNativePeriodizeLiftSite432 (n:=(MC n).val) x,j)
      let p:RawTopNativeJointExpand432 step n→ℝ:=Pi.single (.inl (rawTopNativePeriodizeLiftJet432 (n:=(NF n).val) q)) 1
      have hb:=rawTopNativeJointBondActualLine432 (hNM:=rfl) (D n).T (D n).aD (D n).mD (D n).dD δF δQ Cn rad (a n) (b n) hδQ
        ψ hψ0 hψ he hδ hsmall hQpos hn.member p e c
      have hLeft:p (.inr (e.1,c))=0:=by simp [p,Pi.single_apply]
      have hRight:p (.inr (advance e.1 e.2,c))=0:=by simp [p,Pi.single_apply]
      have hFine:(fun l:Link (NF n).val=>p (.inl (l,c)))=
          (fun l=>rawTopNativePhysicalJetBasis432 (rawTopNativePeriodizeLiftJet432 (n:=(NF n).val) q) l c):=by
        funext l
        simp [p,Pi.single_apply,rawTopNativePhysicalJetBasis432]
      rw [hLeft,hRight,zero_sub,neg_zero,zero_add,hFine] at hb
      have hStart(e0:Draw):
          (rawTopNativeX0ExpansionGeom432 step δF δQ Cn n (D n)).site e.1 ((D n).T.member e0)=
          rawTopNativePeriodizeLiftSite432 (n:=(NF n).val) (z e0):=by
        change endSigned (fineCenter (n:=(NF n).val) (m:=(MC n).val) step.L step.hL rfl (rawTopNativePeriodizeLiftSite432 (n:=(MC n).val) x))
          (canonicalRoute ((D n).T.lift ((D n).T.member e0)))=_
        rw [rawTopNativeFineCenterLifted432 (hNM:=rfl), (D n).T.memberLift,rawTopNativePeriodizedPathEnd432]
      have hSumRead:(∑e0:Draw,sumSigned (fun l=>rawTopNativePhysicalJetBasis432 (rawTopNativePeriodizeLiftJet432 (n:=(NF n).val) q) l c)
        ((rawTopNativeX0ExpansionGeom432 step δF δQ Cn n (D n)).site e.1 ((D n).T.member e0)) P)=∑e0:Draw,F e0 n:=by
        apply Finset.sum_congr rfl
        intro e0 _
        rw [hStart]
      have hb':rawTopNativeJointBondLinear432 (hNM:=rfl) (D n).T (D n).aD (D n).mD (D n).dD δF δQ Cn rad (a n) (b n) hδQ e c p=
        W*∑e0:Draw,sumSigned (fun l=>rawTopNativePhysicalJetBasis432 (rawTopNativePeriodizeLiftJet432 (n:=(NF n).val) q) l c)
        ((rawTopNativeX0ExpansionGeom432 step δF δQ Cn n (D n)).site e.1 ((D n).T.member e0)) P:=hb
      rw [hSumRead] at hb'
      unfold rawTopNativeP2RowJointExpandEntry432 rawTopNativeP2ExpansionCenter432 rawTopNativeP2ExpansionCut432
      rw [rawTopNativeP2RowLiftedNoise432 step n cut center x j c,rawTopNativeJointExpandFineCellLift432]
      unfold rawTopNativeP2ExpansionMatrix432 rawTopNativeP2ReadMatrix432
      simp only [rawTopNativeP2RowLinear432,LinearMap.smul_apply,smul_eq_mul]
      exact congrArg (fun z:ℝ=>A*z) hb'
    exact (Tendsto.congr' (he.mono fun _ h=>h.symm) hPrice.tendsto_limUnder).cauchySeq
  | inr s=>
    cases s
    let z:=rawTopNativeLiftedStepEnd432 x (.inl j)
    obtain ⟨P,hP⟩:=rawTopNativeLiftedCoordinateListBound432 [x,y,z]
    have hx:=hP x (by simp)
    have hy:=hP y (by simp)
    have hz:=hP z (by simp)
    let W:ℝ:=A*((if x=y∧c=d then 1 else 0)-(if z=y∧c=d then 1 else 0))
    have he:∀ᶠ n in atTop,rawTopNativeP2RowJointExpandEntry432 step cutF centerF C x y (.inr (j,c)) (.inr ()) d n=W:=by
      filter_upwards [hCert,eventually_ge_atTop (2*P)] with n hn hnP
      obtain ⟨ψ,hψ0,hψ,he⟩:=hn.center
      have hN:2*P<(MC n).val:=by change 2*P<n+1;omega
      let e:Link (MC n).val:=(rawTopNativePeriodizeLiftSite432 (n:=(MC n).val) x,j)
      let p:RawTopNativeJointExpand432 step n→ℝ:=Pi.single (.inr (rawTopNativePeriodizeLiftSite432 (n:=(MC n).val) y,d)) 1
      have hb:=rawTopNativeJointBondActualLine432 (hNM:=rfl) (D n).T (D n).aD (D n).mD (D n).dD δF δQ Cn rad (a n) (b n) hδQ
        ψ hψ0 hψ he hδ hsmall hQpos hn.member p e c
      have hFine:(fun l:Link (NF n).val=>p (.inl (l,c)))=0:=by funext l;simp [p,Pi.single_apply]
      have hZ:advance e.1 e.2=rawTopNativePeriodizeLiftSite432 (n:=(MC n).val) z:=
        (rawTopNativePeriodizedStepEnd432 x (.inl j)).symm
      have hLeft:p (.inr (e.1,c))=(if x=y∧c=d then 1 else 0):=by
        have hxy:rawTopNativePeriodizeLiftSite432 (n:=(MC n).val) x=rawTopNativePeriodizeLiftSite432 (n:=(MC n).val) y↔x=y:=
          ⟨rawTopNativeLiftSiteNoAlias432 P hN x y hx hy,fun h=>congrArg _ h⟩
        simp [p,e,Pi.single_apply,Prod.ext_iff,hxy]
      have hRight:p (.inr (advance e.1 e.2,c))=(if z=y∧c=d then 1 else 0):=by
        rw [hZ]
        have hzy:rawTopNativePeriodizeLiftSite432 (n:=(MC n).val) z=rawTopNativePeriodizeLiftSite432 (n:=(MC n).val) y↔z=y:=
          ⟨rawTopNativeLiftSiteNoAlias432 P hN z y hz hy,fun h=>congrArg _ h⟩
        simp [p,Pi.single_apply,Prod.ext_iff,hzy]
      rw [hFine,hLeft,hRight] at hb
      have hZero(x:Site (NF n).val)(p:List Step):sumSigned (0:Link (NF n).val→ℝ) x p=0:=by
        have h:=rawTopNativeSignedPathAbs432 (0:Link (NF n).val→ℝ) 0 (by norm_num) (fun _=>by simp) x p
        have hz:|sumSigned (0:Link (NF n).val→ℝ) x p|≤0:=by simpa using h
        exact abs_eq_zero.mp (le_antisymm hz (abs_nonneg _))
      simp only [hZero,Finset.sum_const_zero,mul_zero,add_zero] at hb
      unfold rawTopNativeP2RowJointExpandEntry432 rawTopNativeP2ExpansionCenter432 rawTopNativeP2ExpansionCut432
      rw [rawTopNativeP2RowLiftedNoise432 step n cut center x j c,rawTopNativeJointExpandFrameCellLift432]
      unfold rawTopNativeP2ExpansionMatrix432 rawTopNativeP2ReadMatrix432
      simp only [rawTopNativeP2RowLinear432,LinearMap.smul_apply,smul_eq_mul]
      exact congrArg (fun z:ℝ=>A*z) hb
    exact (Tendsto.congr' (he.mono fun _ h=>h.symm) tendsto_const_nhds).cauchySeq
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeP2ActualNoiseRowExpandingCauchy432
