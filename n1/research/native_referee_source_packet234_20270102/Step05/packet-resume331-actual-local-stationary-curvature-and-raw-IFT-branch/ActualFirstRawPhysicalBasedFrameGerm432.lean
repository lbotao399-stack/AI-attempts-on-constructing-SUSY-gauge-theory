import ActualFirstBasedRawDressedGerm432

/-! Exact same raw selected compact rooted minimizer dressed by the
actual preliminary root-to-member transport. Its selected compact
minimum for the literal based bank is h_raw(i) P_i^-1. This is the
same physical frame, not a new fit; the actual root path is empty.
Local log/mean centering will reenter the true ambient based IFT. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
open XuGap.ActualNativeCurvatureChord851 XuGap.ActualNativeQuaternionChord851
open XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.ActualFrameRowMinimizer851
open XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualU1GaugeAdmissionU01
open XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualNativeSignedPathStokes948
open scoped Matrix BigOperators ContDiff Topology
open Filter
variable {n m:ℕ}[NeZero n][NeZero m]
variable {I TagA TagB Box Edge Face:Type}
 [Fintype I][Nonempty I][DecidableEq I][Fintype TagA][Nonempty TagA]
 [Fintype TagB][Nonempty TagB][Fintype Box][Nonempty Box][Fintype Edge][Fintype Face]
variable {JN:ℕ}
variable (G:RawPredictorGeometry (n:=n) (m:=m) (Patch:=I) (Order:=FrameOrder)
 (TagA:=TagA) (TagB:=TagB) (Box:=Box) (Edge:=Edge) (Face:=Face) JN)
local notation "U0"=>(fun (_:Link n)=>(1:SU2))
local notation "Z"=>FrameVec I
local notation "F"=>ActualOldBasedMatrixBank432 I
local notation "V"=>Fin 3→ℝ
local notation "S"=>I→V

theorem actualFirstRawBasedDressedIFTReentry432
    (ψ:F→Z)(hψ0:ψ actualOldBasedFlatBank432=0)
    (hUniq:∀ᶠ p in 𝓝 ((actualOldBasedFlatBank432 (I:=I)),(0:Z)),actualOldBasedFrameY432 p.1 p.2=0↔ψ p.1=p.2)
    (φ:S→V)(hφ0:φ 0=0)(hφ:ContDiffAt ℝ ⊤ φ 0)(rad:ℝ)
    (hUnique:∀ᶠ v in 𝓝 (0:S),actualOldCompactCenterCondition432 rawTopNativeFixedSampleExp432 rad v (actualFrameExpGroup (φ v))∧
      ∀c:SU2,actualOldCompactCenterCondition432 rawTopNativeFixedSampleExp432 rad v c→c=actualFrameExpGroup (φ v))
    (y:Site m)(p:I→List Step)(hp:p (G.root y)=[]):
    ∀ᶠ U:Config n in 𝓝 U0,∀i:I,
      actualFirstRawDressedMin432 G y p U i=
        (actualFrameExpGroup (fun c=>ψ (actualFirstBasedGroupMatrixBank432 (actualFirstRawDressedBank432 G y p U)) (G.root y,c)))⁻¹*
          actualFrameExpGroup (fun c=>ψ (actualFirstBasedGroupMatrixBank432 (actualFirstRawDressedBank432 G y p U)) (i,c)):=by
  let ℓ:Config n→S:=fun U i=>actualOldCompactLogVector432 (actualFirstRawDressedMin432 G y p U i)
  let z:Config n→Z:=fun U p=>actualOldCompactLogVector432
       (actualFrameExpGroup (φ (ℓ U))*actualFrameExpGroup (ℓ U p.1)) p.2
  let A:Config n→F:=fun U=>actualFirstBasedGroupMatrixBank432 (actualFirstRawDressedBank432 G y p U)
  have hℓ:Tendsto ℓ (𝓝 U0) (𝓝 0):=actualFirstRawDressedLogTendsto432 G y p
  have hφt:Tendsto (fun U=>φ (ℓ U)) (𝓝 U0) (𝓝 (0:V)):=by
    have h:=hφ.continuousAt.tendsto.comp hℓ
    simpa only [Function.comp_def,hφ0] using h
  have hLogProd:ContDiffAt ℝ ⊤ (fun p:V×V=>actualOldCompactLogVector432 (actualFrameExpGroup p.1*actualFrameExpGroup p.2)) (0,0):=by
    apply actualOldCompactLogSmoothAtIdentity432
    · simp [actualOldFrameExpZero432]
    · intro a b
      rw [show (fun p:V×V=>fundamental (actualFrameExpGroup p.1*actualFrameExpGroup p.2) a b)=
        (fun p:V×V=>∑j:Fin 2,actualFrameExp p.1 a j*actualFrameExp p.2 j b) by
          funext p;simp [fund_mul,actualFrameExpGroupMatrix,Matrix.mul_apply]]
      apply ContDiffAt.sum
      intro j _
      exact ((actualFrameExpEntrySmooth432 a j).contDiffAt.comp _ contDiffAt_fst).mul
        ((actualFrameExpEntrySmooth432 j b).contDiffAt.comp _ contDiffAt_snd)
  have hLog0:actualOldCompactLogVector432 (actualFrameExpGroup (0:V)*actualFrameExpGroup (0:V))=0:=by
    rw [actualOldFrameExpZero432,mul_one]
    funext c
    fin_cases c <;> simp [actualOldCompactLogVector432,fund_one]
  have hz:Tendsto z (𝓝 U0) (𝓝 (0:Z)):=by
    apply tendsto_pi_nhds.mpr
    intro p
    have hi:Tendsto (fun U=>ℓ U p.1) (𝓝 U0) (𝓝 (0:V)):=by
      exact (tendsto_pi_nhds.mp hℓ) p.1
    have h:=hLogProd.continuousAt.tendsto.comp (hφt.prodMk_nhds hi)
    have h':Tendsto (fun U=>actualOldCompactLogVector432 (actualFrameExpGroup (φ (ℓ U))*actualFrameExpGroup (ℓ U p.1))) (𝓝 U0) (𝓝 (0:V)):=by
      simpa only [Function.comp_def,hLog0] using h
    exact (tendsto_pi_nhds.mp h') p.2
  have hA:Tendsto A (𝓝 U0) (𝓝 actualOldBasedFlatBank432):=actualFirstRawDressedBankTendsto432 G y p
  have hE:∀ᶠ U:Config n in 𝓝 U0,∀i:I,actualFrameExpGroup (ℓ U i)=actualFirstRawDressedMin432 G y p U i:=by
    filter_upwards [actualFirstRawDressedChordSmall432 G y p 2 (by norm_num)] with U hU
    exact fun i=>actualOldCompactLogExp432 _ (hU i)
  filter_upwards [hE,hℓ.eventually hUnique,(hA.prodMk_nhds hz).eventually hUniq] with U hU hC hIf
  let c:=actualFrameExpGroup (φ (ℓ U))
  have hZ(i:I):actualFrameExpGroup (fun a=>z U (i,a))=c*actualFirstRawDressedMin432 G y p U i:=by
    have hch:chord (c*actualFrameExpGroup (ℓ U i))<2:=hC.1.2.1 i
    change actualFrameExpGroup (actualOldCompactLogVector432 (c*actualFrameExpGroup (ℓ U i)))=c*actualFirstRawDressedMin432 G y p U i
    rw [actualOldCompactLogExp432 _ hch,hU i]
  have hzero:∀a:Fin 3,∑i:I,z U (i,a)=0:=hC.1.2.2
  have hmin:∀h:I→SU2,totalCost (actualFirstRawDressedBank432 G y p U) (actualOldUniformReference432 FrameOrder)
       (fun i=>actualFrameExpGroup (fun a=>z U (i,a)))≤
       totalCost (actualFirstRawDressedBank432 G y p U) (actualOldUniformReference432 FrameOrder) h:=by
    intro h
    rw [show (fun i=>actualFrameExpGroup (fun a=>z U (i,a)))=(fun i=>c*actualFirstRawDressedMin432 G y p U i) from funext hZ]
    rw [rawTopNativeRawCompactCostCommonLeft432]
    exact actualFirstRawDressedMinCost432 G y p U h
  have hY:=actualFirstBasedCompactAmbientStationary432 (actualFirstRawDressedBank432 G y p U) (z U) hmin hzero
  have hEq:ψ (A U)=z U:=hIf.mp hY
  intro i
  change actualFirstRawDressedMin432 G y p U i=(actualFrameExpGroup (fun a=>ψ (A U) (G.root y,a)))⁻¹*
     actualFrameExpGroup (fun a=>ψ (A U) (i,a))
  rw [hEq,hZ,hZ,actualFirstRawDressedMinRoot432 G y p hp,mul_one,inv_mul_cancel_left]

/-- Reinsert the exact same actual preliminary transport and obtain the
literal physical raw rooted minimizer, not a different selected fit. -/
theorem actualFirstRawPhysicalBasedFrameGerm432
    (ψ:F→Z)(hψ0:ψ actualOldBasedFlatBank432=0)
    (hUniq:∀ᶠ q in 𝓝 ((actualOldBasedFlatBank432 (I:=I)),(0:Z)),actualOldBasedFrameY432 q.1 q.2=0↔ψ q.1=q.2)
    (φ:S→V)(hφ0:φ 0=0)(hφ:ContDiffAt ℝ ⊤ φ 0)(rad:ℝ)
    (hUnique:∀ᶠ v in 𝓝 (0:S),actualOldCompactCenterCondition432 rawTopNativeFixedSampleExp432 rad v (actualFrameExpGroup (φ v))∧
      ∀c:SU2,actualOldCompactCenterCondition432 rawTopNativeFixedSampleExp432 rad v c→c=actualFrameExpGroup (φ v))
    (y:Site m)(p:I→List Step)(hp:p (G.root y)=[]):
    ∀ᶠ U:Config n in 𝓝 U0,∀i:I,
      rawRootedMin432 G U y i=
        (actualFrameExpGroup (fun c=>ψ (actualFirstBasedGroupMatrixBank432 (actualFirstRawDressedBank432 G y p U)) (G.root y,c)))⁻¹*
          actualFrameExpGroup (fun c=>ψ (actualFirstBasedGroupMatrixBank432 (actualFirstRawDressedBank432 G y p U)) (i,c))*
          actualFirstRawDressedPrelim432 G y p U i:=by
  filter_upwards [actualFirstRawBasedDressedIFTReentry432 G ψ hψ0 hUniq φ hφ0 hφ rad hUnique y p hp] with U hU
  intro i
  have h:=hU i
  unfold actualFirstRawDressedMin432 at h
  rw [←h,inv_mul_cancel_right]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstRawBasedDressedIFTReentry432
#print axioms Step17Source.Occupied.Marked.actualFirstRawPhysicalBasedFrameGerm432
