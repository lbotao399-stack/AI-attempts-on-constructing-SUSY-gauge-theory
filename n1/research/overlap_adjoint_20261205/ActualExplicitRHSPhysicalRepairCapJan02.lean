import ActualCorrectedRepairReferenceNetJan02
import ActualOldRHSRepairReferenceBorel432
import OriginalActualRepairPathCompatibility851

/-! Fixed literal compact reference net, finite rank radius
schedule and actual RHS physical cap. Boundary geometry is the
original geometric source receipt; no extra field admissibility
or positive mass gap. Source-only pending complete imports. -/
namespace Step17Source.Occupied.Marked
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualNativeQuaternionChord851 XuGap.ActualRepairPathCompatibility851
  XuGap.ActualRepairLocalNet851 XuGap.ActualRepairReferenceCell851
  XuGap.ActualRepairReferenceSchedule851 XuGap.ActualRepairReferenceGenerated851
  XuGap.ActualRepairedGaugeFrame851 XuGap.ActualNativeFaceSelectorBall851
  XuGap.ActualCorrectedRepairReferenceNetJan02
noncomputable section

def actualExplicitRepairChosenGroupNetJan02(C0:ℕ):Finset SU2:=by
  classical
  exact if h:0<C0 then
    Classical.choose (actualCompactGroupNet ((C0:ℝ)⁻¹) (by positivity))
  else {1}

theorem actualExplicitRepairChosenGroupNetApproxJan02(C0:ℕ)(hC0:0<C0)(u:SU2):
    ∃v∈actualExplicitRepairChosenGroupNetJan02 C0,chord (u*v⁻¹)≤(C0:ℝ)⁻¹:=by
  classical
  unfold actualExplicitRepairChosenGroupNetJan02
  rw [dif_pos hC0]
  obtain ⟨v,hv,h⟩:=(Classical.choose_spec
    (actualCompactGroupNet ((C0:ℝ)⁻¹) (by positivity))) u
  exact ⟨v,hv,le_of_lt h⟩

def actualExplicitRepairReferenceNetJan02(H C0:ℕ):
    (Fin 4→ℕ)→List (Index→SU2):=
  fun _=>actualReferenceFrameNetJan02 (4*H) (actualExplicitRepairChosenGroupNetJan02 C0)

def actualExplicitRepairRadiusConstantJan02(K:ℕ→ℕ):ℕ→ℕ
  | 0=>max 1 (K 0+2)
  | j+1=>max (actualExplicitRepairRadiusConstantJan02 K j) (K (j+1)+2)

def actualExplicitRepairRadiusJan02(C0:ℕ)(K:ℕ→ℕ)(j:ℕ):ℝ:=
  (actualExplicitRepairRadiusConstantJan02 K j:ℝ)/(C0:ℝ)

theorem actualExplicitRepairRadiusPositiveJan02(K:ℕ→ℕ)(j:ℕ):
    1≤actualExplicitRepairRadiusConstantJan02 K j:=by
  induction j with
  | zero=>exact le_max_left _ _
  | succ j ih=>exact ih.trans (le_max_left _ _)

theorem actualExplicitRepairRadiusDominatesJan02(C0:ℕ)(hC0:0<C0)(K:ℕ→ℕ)(j:ℕ):
    (C0:ℝ)⁻¹≤actualExplicitRepairRadiusJan02 C0 K j:=by
  rw [actualExplicitRepairRadiusJan02,inv_eq_one_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast actualExplicitRepairRadiusPositiveJan02 K j)
    (by positivity)

variable {n:ℕ}[NeZero n]

/-- The actual original physical record's finite boundary
extension condition, only on the real five processed ranks.
This is supplied by true rectangular incidence, original
boundary frame extension and fixed full reference net. -/
structure ActualRHSPhysicalRepairCapReceiptJan02
    (rec:ActualOldRHSRepairInstruction432 (n:=n))(a:ℝ)(R:ℕ→ℝ)(eta:ℝ):Prop where
  tolerance:∀k,a≤actualExtendedRepairTolerance432 R k
  nonneg:∀k,0≤actualExtendedRepairTolerance432 R k
  eta:∀k<5,4*actualExtendedRepairTolerance432 R k≤eta
  rank:∀c e,e∈(actualExtendedRepairCellComplex432 rec.cells).closure c→
    (actualExtendedRepairCellComplex432 rec.cells).owns e≠c→
    actualExtendedRepairRank432 rec.rank ((actualExtendedRepairCellComplex432 rec.cells).owns e)<
      actualExtendedRepairRank432 rec.rank c
  face:∀x j i,j≠i→actualExtendedRepairRank432 rec.rank
    ((actualExtendedRepairCellComplex432 rec.cells).faceCell x j i)<5
  boundary:∀U:Config n,∀g,∀c,actualExtendedRepairRank432 rec.rank c<5→
    ¬passes (actualExtendedRepairCellComplex432 rec.cells) U c a→
    (∀c',actualExtendedRepairRank432 rec.rank c'<actualExtendedRepairRank432 rec.rank c→
      passes (actualExtendedRepairCellComplex432 rec.cells)
        (repairedReference (actualExtendedRepairCellComplex432 rec.cells) U a g) c'
        (actualExtendedRepairTolerance432 R (actualExtendedRepairRank432 rec.rank c')))→
    ∃f∈actualExtendedRepairNet432 rec.net c,boundaryFit
      (actualExtendedRepairCellComplex432 rec.cells)
      (repairedReference (actualExtendedRepairCellComplex432 rec.cells) U a g) c f
      (actualExtendedRepairTolerance432 R (actualExtendedRepairRank432 rec.rank c))

/-- Original physical repaired reference has the true
all-raw-U cap, including arbitrary sampled Haar site frame.
The physical rank-five virtual cell is not requested to fit. -/
theorem actualExplicitRHSPhysicalRepairCapJan02
    (U:Config n)(gf:Site n→SU2)(a:ℝ)(R:ℕ→ℝ)
    (rec:ActualOldRHSRepairInstruction432 (n:=n))(eta:ℝ)
    (H:ActualRHSPhysicalRepairCapReceiptJan02 rec a R eta)
    (x:Site n)(j i:Fin 4)(hne:j≠i):
    chord (plaquetteGroup (actualOldRHSRepairRecordValue432 U gf a R rec) x j i)≤eta:=by
  unfold actualOldRHSRepairRecordValue432 actualPhysicalRepairGeneratedReference432
  rw [gaugeFramePlaquetteChord]
  exact actualGeneratedPhysicalFaceCapJan02
    (actualExtendedRepairCellComplex432 rec.cells) (gaugeFrame gf U) a
    (actualExtendedRepairTolerance432 R) H.tolerance H.nonneg
    (actualExtendedRepairRank432 rec.rank) (actualExtendedRepairNet432 rec.net) 5
    H.rank (H.boundary _) eta H.eta x j i (H.face x j i hne)

variable {m:ℕ}[NeZero m]

/-- Exact fixed pre-fit pair of original repair records with
the same original compact clip and deterministic occupied
small-cap budget. Every structural premise is explicit. -/
structure ActualExplicitRepairPairStageReceiptJan02
    (HF HC C0F C0C:ℕ)
    (refF refC:(Fin 4→ℕ)→List (Index→SU2))(radF radC:ℕ→ℝ)
    (RF:ActualOldRHSRepairInstruction432 (n:=n))
    (RC:ActualOldRHSRepairInstruction432 (n:=m))
    (KF KC:ℕ→ℕ)(etaF etaC d0 eta:ℝ)(χ:ℝ→ℝ):Prop where
  c0F:0<C0F
  c0C:0<C0C
  netF:refF=actualExplicitRepairReferenceNetJan02 HF C0F
  netC:refC=actualExplicitRepairReferenceNetJan02 HC C0C
  radF_eq:radF=actualExplicitRepairRadiusJan02 C0F KF
  radC_eq:radC=actualExplicitRepairRadiusJan02 C0C KC
  fine:ActualRHSPhysicalRepairCapReceiptJan02 RF ((C0F:ℝ)⁻¹) radF etaF
  coarse:ActualRHSPhysicalRepairCapReceiptJan02 RC ((C0C:ℝ)⁻¹) radC etaC
  etaF_nonneg:0≤etaF
  etaC_nonneg:0≤etaC
  clip:∀s,0≤χ s∧χ s≤1
  d0nonneg:0≤d0
  fineSmall:etaF≤eta
  coarseClipSmall:etaC+8*d0≤eta

end
end Step17Source.Occupied.Marked
