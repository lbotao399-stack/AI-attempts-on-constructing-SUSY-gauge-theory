import ActualExplicitRemoteENoiseMarginJan02
import ActualIntrinsicLocalGuardedPriorJan02
import ActualIntrinsicLocalPriorRemoteRecipeJan02

/-! Exact original complete remote E guard on the canonical
local physical chart itself. No global class representative
or aggregate good/hard callback. The remaining source input
is literal stationary relative mean and face curvature
on the same physical registered incident source. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
open XuGap.ActualNativeCurvatureChord851 XuGap.ActualU1GaugeAdmissionU01
open scoped BigOperators
noncomputable section
variable {N:ℕ+}{I RR E K:Type}
 [Fintype I][DecidableEq I][Fintype RR][DecidableEq E][DecidableEq K]
local instance : NeZero N.val:=⟨N.ne_zero⟩
variable [LinearOrder (SignedSlot (Slot N.val))]
variable (A:ActualOrdinaryHeldPhysicalCoordinates N I RR)(mult:E→ℕ)(Klocal:Finset K)
variable (R:ActualIntrinsicPriorGuardJan02 A mult Klocal)
local notation "Copy"=>Σe:E,Fin(mult e)
local notation "Face"=>RegisteredFace N.val
local notation "G"=>actualIntrinsicPriorGuardGeometryJan02 A mult Klocal R
local notation "incident" c f=>∃x∈G.ESupport c,x∈actualOldIncomingFaceVertices432 f

/-- Literal complete remote recipe implies both original
face inputs and the true hard/interior argument roster.
The last alternative means a genuine tree link with no
active coordinate at all, not an omitted active color. -/
structure ActualIntrinsicRemoteEGeometryReceiptJan02 where
  hardInt:∀c,G.Ehard c=G.Eint c
  faceSources:∀c,G.remote c=true→∀f:Face,incident c f→∀l∈actualOldIncomingFaceLinks432 f,
    A.frozen l=false∧(l∈G.Eint c∨∀i:I,(A.w.loc i).1≠l)

section CompleteRemoteSource
open XuGap.ActualGeneratedSeedGeometry851
open XuGap.ActualGeneratedAffineMask851
variable {M:ℕ+}{Seed:Type}[Fintype Seed]
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable (L:ℕ)(sites:Seed→Finset (NativeSite M.val))(r:ℝ)(tree:Link N.val→Bool)
variable (remoteRoster:ActualOldWholeSiteRemoteRead432 (N:=N)(M:=M) mult)
variable (fullRaw:Copy→Finset (Link N.val))
local notation "R0"=>explicitWholeSiteFullRemoteRosterJan02 mult tree remoteRoster fullRaw
variable (hradius:0≤r)
variable (hHardInt:∀c,G.Ehard c=G.Eint c)
variable (hInt:∀c,G.Eint c=(fullRaw c).filter (fun l=>actualActiveLink sites L r tree l=true))
variable (hRemote:∀c,G.remote c=actualOldWholeSiteCompleteRemote432 L sites r tree R0 c)
variable (hFaceRaw:∀c,actualOldOccupiedIncomingGoodReads432 (G.ESupport c)⊆fullRaw c)
variable (hFrozen:∀l,A.frozen l=actualFrozenLink sites L r tree l)
variable (hActive:∀i:I,actualActiveLink sites L r tree (A.w.loc i).1=true)

/-- The original COMPLETE REMOTE roster and actual active
coordinate registry produce the geometric margin receipt.
No separate face-friendly choice of repaired/frozen field.
Every positive incident face link is in the genuine full
raw guard list including its original negative tests. -/
def actualIntrinsicRemoteEGeometryFromCompleteRemoteJan02:
    ActualIntrinsicRemoteEGeometryReceiptJan02 A mult Klocal R where
  hardInt:=hHardInt
  faceSources:=by
    classical
    intro c hr f hf l hl
    obtain ⟨x,hx,hv⟩:=hf
    have hFull:l∈fullRaw c:=hFaceRaw c
      (by
        unfold actualOldOccupiedIncomingGoodReads432 actualOldIncomingFlagCompleteReads432
        exact Finset.mem_biUnion.mpr ⟨x,hx,Finset.mem_biUnion.mpr
          ⟨f,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩,hl⟩⟩)
    have hRemote0:actualOldWholeSiteCompleteRemote432 L sites r tree R0 c=true:=
      (hRemote c).symm.trans hr
    cases ht:tree l with
    | true=>
      constructor
      · rw [hFrozen];simp [actualFrozenLink,ht]
      · right
        intro i hi
        have h:=hActive i
        rw [hi,actualActiveLink,ht] at h
        simp at h
    | false=>
      have hn:l∈R0.nonTree c:=by
        simpa [explicitWholeSiteFullRemoteRosterJan02,actualOldWholeSiteActualNonTreeInputs432] using
          (Finset.mem_filter.mpr ⟨hFull,ht⟩)
      have hf:=actualOldWholeSiteRemote_noFrozen432 L sites r tree R0 c
        (actualOldWholeSiteCompleteRemoteOldNecessary432 L sites r tree R0 c hradius hRemote0) l hn
      constructor
      · rw [hFrozen];exact hf
      · left
        rw [hInt]
        exact Finset.mem_filter.mpr ⟨hFull,by simp [actualActiveLink,ht,hf]⟩
end CompleteRemoteSource

variable (t cchart δInt ε:ℝ)(χowner:ℝ→ℝ)
local notation "scale"=>t*Real.sqrt A.y
local notation "χHard"=>fun (_:Link N.val) u=>smallProfile χowner (2*(cchart*t)) u
local notation "χInt"=>fun (_:Link N.val) u=>smallProfile χowner (δInt*scale/8) u

/-- The true same-chart original relative stationary
linearized values and face source. The auxiliary ideal
field is reconstructed from relative coordinates and the
actual copied field A.Ubar, not free choice of gauge field. -/
structure ActualIntrinsicRemoteEStationaryReceiptJan02 where
  relative:Copy→Face→Link N.val→Fin 3→ℝ
  broadRelative:Copy→Link N.val→Link N.val→Fin 3→ℝ
  face:∀c,G.remote c=true→∀f:Face,incident c f→
    chord (plaquetteGroup (actualRemoteEIdealFieldJan02 A (relative c f)) f.1
      (orderedFaceAxis f.2 0) (orderedFaceAxis f.2 1))≤t/4
  mean:∀c,G.remote c=true→∀f:Face,incident c f→∀l∈actualOldIncomingFaceLinks432 f,∀k,
    |actualCOuterHeldA A 0 (l,k)-relative c f l k|≤ε
  broad:∀c,G.remote c=true→∀l∈G.Ehard c,
    ∑k:Fin 3,|broadRelative c l l k|≤cchart*t
  broadMean:∀c,G.remote c=true→∀l∈G.Ehard c,∀k,
    |actualCOuterHeldA A 0 (l,k)-broadRelative c l l k|≤ε

variable (geo:ActualIntrinsicRemoteEGeometryReceiptJan02 A mult Klocal R)
variable (stationary:ActualIntrinsicRemoteEStationaryReceiptJan02 A mult Klocal R t cchart ε)
variable (hy:0<A.y)
variable (hStage:0<t∧0<cchart∧0<δInt∧0≤ε∧δInt≤1/12∧δInt≤cchart/6∧
  ε≤t/48∧ε≤cchart*t/24)
variable (hzero:∀x:ℝ,4≤x→χowner x=0)(hone:∀x:ℝ,0≤x→x≤1→χowner x=1)

/-- Nonzero actual original interior product bounds each
true regular argument's complete standardized noise radius. -/
theorem actualIntrinsicRemoteEIntNoiseJan02(c:Copy)(z:A.used→ℝ)
    (h:actualOldOccupiedIntProduct432 A χInt (G.Eint c) z≠0)
    (l:Link N.val)(hl:l∈G.Eint c):
    actualOldOccupiedUsedNoiseRadius432 A z l≤δInt*scale/4:=by
  have hh:smallProfile χowner (δInt*scale/8) (actualOldOccupiedUsedNoiseRadius432 A z l)≠0:=by
    intro hz
    apply h
    unfold actualOldOccupiedIntProduct432
    exact Finset.prod_eq_zero hl hz
  have hs:0<δInt*scale/8:=by
    have ht:=hStage.1
    have hδ:=hStage.2.2.1
    positivity
  have hr:=actualSmallProfileUpper χowner _ _ hs hzero hh
  linarith

/-- Exact four-letter physical cap; inverse uses the same
stored positive edge and does not introduce another error. -/
theorem actualIntrinsicRemoteEFaceCapJan02(U B:Config N.val)
    (p:Face)(d ε0:ℝ)(hε:0≤ε0)
    (hB:chord (plaquetteGroup B p.1 (orderedFaceAxis p.2 0) (orderedFaceAxis p.2 1))≤d)
    (hU:∀l∈actualOldIncomingFaceLinks432 p,chord (U l*(B l)⁻¹)≤ε0):
    chord (plaquetteGroup U p.1 (orderedFaceAxis p.2 0) (orderedFaceAxis p.2 1))≤d+4*ε0:=by
  let W:Config N.val:=fun l=>if l∈actualOldIncomingFaceLinks432 p then U l else B l
  have hw:∀l,chord (W l*(B l)⁻¹)≤2*(ε0/2):=by
    intro l
    by_cases hl:l∈actualOldIncomingFaceLinks432 p
    · simpa [W,hl] using hU l hl
    · have hz:chord (1:SU2)=0:=by rw [←chordEuclidean,sub_self,norm_zero]
      simp only [W,if_neg hl,mul_inv_cancel,hz]
      linarith
  have hp:=actualRepairedPlaquetteCap W B p.1 (orderedFaceAxis p.2 0)
    (orderedFaceAxis p.2 1) (ε0/2) d hw hB
  have he:plaquetteGroup W p.1 (orderedFaceAxis p.2 0) (orderedFaceAxis p.2 1)=
      plaquetteGroup U p.1 (orderedFaceAxis p.2 0) (orderedFaceAxis p.2 1):=by
    unfold plaquetteGroup
    simp [W,actualOldIncomingFaceLinks432]
  rw [he] at hp
  linarith

/-- Genuine same local chart original remote E margin. No
additional aggregate source check at numerical values,
and no independent chart or extrapolation. -/
theorem actualIntrinsicRemoteEGuardMarginJan02(c:Copy)(z:A.used→ℝ)
    (hr:G.remote c=true)(hi:actualOldOccupiedIntProduct432 A χInt (G.Eint c) z≠0):
    actualOldOccupiedIncomingGood432 (A.rawNative z) t (G.ESupport c)=true∧
    actualOldOccupiedHardProduct432 A χHard (G.Ehard c) z=1:=by
  have ht:=hStage.1
  have hc:=hStage.2.1
  have hδ:=hStage.2.2.1
  have he0:=hStage.2.2.2.1
  have hδ1:=hStage.2.2.2.2.1
  have hδ2:=hStage.2.2.2.2.2.1
  have he1:=hStage.2.2.2.2.2.2.1
  have he2:=hStage.2.2.2.2.2.2.2
  let η0:=3*(ε+δInt*t/4)
  have hη0:0≤η0:=by dsimp [η0];positivity
  have hη1:η0≤t/8:=by
    dsimp [η0]
    nlinarith [mul_le_mul_of_nonneg_right hδ1 ht.le]
  have hη2:η0≤cchart*t/4:=by
    dsimp [η0]
    nlinarith [mul_le_mul_of_nonneg_right hδ2 ht.le]
  have hN:=fun l hl=>actualIntrinsicRemoteEIntNoiseJan02 A mult Klocal R t cchart δInt ε χowner hy hStage hzero
    c z hi l hl
  constructor
  · unfold actualOldOccupiedIncomingGood432
    apply decide_eq_true
    intro x hx
    unfold actualOldIncomingFlagBad432
    apply decide_eq_false
    rintro ⟨p,hp,hbad⟩
    have hface:incident c p:=⟨x,hx,hp⟩
    have hlink:∀l∈actualOldIncomingFaceLinks432 p,
      chord (A.rawNative z l*(actualRemoteEIdealFieldJan02 A (stationary.relative c p) l)⁻¹)≤η0:=by
      intro l hl
      obtain ⟨hf,hsource⟩:=geo.faceSources c hr p hface l hl
      have hUsed:∀i:I,(A.w.loc i).1=l→i∈A.used:=by
        rcases hsource with hE|hTree
        · exact G.EintUsed c l hE
        · intro i hi
          exact False.elim (hTree i hi)
      have hnoise:actualOldOccupiedUsedNoiseRadius432 A z l≤δInt*t*Real.sqrt A.y/4:=by
        rcases hsource with hE|hTree
        · simpa [mul_assoc] using hN l hE
        · unfold actualOldOccupiedUsedNoiseRadius432
          simp [hTree]
          positivity
      exact actualRemoteEIdealChordJan02 A z l (stationary.relative c p) ε δInt t hy hf
        hUsed (stationary.mean c hr p hface l hl) hnoise
    have hcap:=actualIntrinsicRemoteEFaceCapJan02 (A.rawNative z)
      (actualRemoteEIdealFieldJan02 A (stationary.relative c p)) p (t/4) η0 hη0
      (stationary.face c hr p hface) hlink
    exact (not_lt_of_ge (show chord (plaquetteGroup (A.rawNative z) p.1
      (orderedFaceAxis p.2 0) (orderedFaceAxis p.2 1))≤t by linarith)) hbad
  · unfold actualOldOccupiedHardProduct432
    apply Finset.prod_eq_one
    intro l hl
    have hi0:l∈G.Eint c:=by rwa [←geo.hardInt c]
    have hh:=actualRemoteEIdealBroadJan02 A z l (stationary.broadRelative c l)
      ε δInt t cchart hy (G.EhardUsed c l hl) (stationary.broadMean c hr l hl)
      (by simpa [mul_assoc] using hN l hi0) (stationary.broad c hr l hl)
    have hR:actualOldOccupiedHeldPhysicalRadius432 A z l≤2*(cchart*t):=by linarith
    have hnon:0≤actualOldOccupiedHeldPhysicalRadius432 A z l:=Real.sqrt_nonneg _
    have hdiv:actualOldOccupiedHeldPhysicalRadius432 A z l/(2*(cchart*t))≤1:=
      (div_le_iff₀ (by positivity)).2 (by simpa using hR)
    have hdiv0:0≤actualOldOccupiedHeldPhysicalRadius432 A z l/(2*(cchart*t)):=
      div_nonneg hnon (by positivity)
    exact hone _ (sq_nonneg _) (by nlinarith)

end
end Step17Source.Occupied.Marked
