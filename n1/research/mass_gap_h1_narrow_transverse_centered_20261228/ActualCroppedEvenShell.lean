import XuGap.ActualOriginalRealChargeCrop
import XuGap.ActualNarrowCroppedBox
import XuGap.ActualMovingNull
import XuGap.ActualRefinedOddBand
import XuGap.ActualNarrowShellSum
noncomputable section
open MeasureTheory Real Filter Topology
open scoped ComplexConjugate SchwartzMap FourierTransform ContDiff ENat InnerProductSpace
namespace XuGap
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
omit [CompleteSpace H] in
theorem actualBandAct_sandwich (Q L Y R:H→L[ℂ] H) (hL:Commute Q L) (hR:Commute Q R):
    bandAct Q false (L*Y*R)=L*bandAct Q false Y*R:=by
  change descentPhase • (Q*(L*Y*R)-(L*Y*R)*Q)=L*(descentPhase • (Q*Y-Y*Q))*R
  rw [mul_smul_comm,smul_mul_assoc]
  congr 1
  calc
    _ = (Q*L)*Y*R-L*Y*(R*Q):=by noncomm_ring
    _ = _ :=by rw [hL.eq,←hR.eq];noncomm_ring

variable {ι L0:Type*} [Group L0] [TopologicalSpace L0] {S:JointSpectrum H}
 (X:ContinuumSector S L0 ι) {E:ℝ} (he:0<E) (z:ℂ)
theorem actualCroppedBandAct_moving (a b c d:ℝ) (Y:H→L[ℂ] H) (x:Momentum):
    bandAct (X.fields.susy.scaledRealCut z X.energy he (by norm_num:0<(1:ℝ))) false
      (S.moving (S.read (actualTransverseCropSymbol E he.le a b c d)*Y*
        S.read (actualTransverseCropSymbol E he.le a b c d)) E 1 x)=
    S.moving (S.read (actualTransverseCropSymbol E he.le a b c d)*
      bandAct (X.fields.susy.scaledRealCut z X.energy he (by norm_num:0<(1:ℝ))) false Y*
        S.read (actualTransverseCropSymbol E he.le a b c d)) E 1 x :=by
  let Q:=X.fields.susy.scaledRealCut z X.energy he (by norm_num:0<(1:ℝ))
  let F:=S.read (actualTransverseCropSymbol E he.le a b c d)
  have hF:Commute Q F:=actualRealCut_commCrop X E he 1 (by norm_num) z a b c d
  have hW (x:Momentum):Commute Q (S.bandWave E x):=
    (actualRealCut_commMove X E he 1 (by norm_num) z x).mul_right
      (Superalgebra.realCut_commute X.energy he (by norm_num:0<(1:ℝ)) z)
  rw [S.moving_eq,S.moving_eq]
  change bandAct Q false (S.bandWave E (1 • x)*(F*Y*F)*S.bandWave E (1 • (-x)))=_
  rw [actualBandAct_sandwich Q _ _ _ (hW _) (hW _),actualBandAct_sandwich Q F Y F hF hF]

theorem actualNarrowVolume {δ τ:ℝ} (hd:0<δ) (ht:0<τ):
    √(actualNarrowWidths δ (8*τ) 0*actualNarrowWidths δ (8*τ) 1*actualNarrowWidths δ (8*τ) 2)≤
      8*√8*min δ τ*√τ:=by
  change √(min (2*δ) (8*τ)*min (2*δ) (8*τ)*(8*τ))≤_
  have hn:0≤min (2*δ) (8*τ):=by positivity
  rw [sqrt_mul (by positivity),sqrt_mul_self hn,sqrt_mul (by norm_num:0≤(8:ℝ))]
  have h:min (2*δ) (8*τ)≤8*min δ τ:=by
    by_cases hδ:δ≤τ
    · rw [min_eq_left hδ]
      exact (min_le_left _ _).trans (by linarith)
    · rw [min_eq_right (le_of_not_ge hδ)]
      exact min_le_right _ _
  exact (mul_le_mul_of_nonneg_right h (by positivity)).trans_eq (by ring_nf)

theorem actualCropped_evenShell (bgrid:BandGrid E) (a b c d:ℝ) (Y:H→L[ℂ] H)
    {δ K:ℝ} (hd:0<δ) (hab:b-a≤δ) (hcd:d-c≤δ) (hK:0≤K)
    (hOdd:∀ (w:Fin 3→ℝ), (∀ i,0<w i)→∀ x:Momentum,
      ‖∫ y,boxKernel spatialKernel w 0 y • bandAct
        (X.fields.susy.scaledRealCut z X.energy he (by norm_num:0<(1:ℝ))) false
        (S.moving (S.read (actualTransverseCropSymbol E he.le a b c d)*Y*
          S.read (actualTransverseCropSymbol E he.le a b c d)) E 1 (x+spaceVector y))‖≤
      K*√(w 0*w 1*w 2))
    {τ:ℝ} (ht:0<τ) {g u:𝓢(Momentum,ℂ)} (hu:∀ k,u k≠0→‖k‖≤8)
    (hg:∀ k,u k*(⟪k,(2:ℝ) • nullChart z⟫_ℝ:ℂ)=g k):
    ‖shellRead g τ (S.moving (S.read (actualTransverseCropSymbol E he.le a b c d)*Y*
      S.read (actualTransverseCropSymbol E he.le a b c d)) E 1)‖≤
      (2*spinCost z*√E*shellCost u*K*(8*√8))*actualNarrowShellCost δ τ :=by
  let F:=S.read (actualTransverseCropSymbol E he.le a b c d)
  let A:=S.moving (F*Y*F) E 1
  let Q:=X.fields.susy.scaledRealCut z X.energy he (by norm_num:0<(1:ℝ))
  have hreg:=S.moving_regular (F*Y*F) he.le 1
  have hin: shellRead u τ (fun x=>bandAct Q false (A x))=
    shellRead u τ (fun x=>∫ y,boxKernel spatialKernel (actualNarrowWidths δ (8*τ)) 0 y •
      bandAct Q false (A (x+spaceVector y))) :=by
    simp_rw [show ∀ x,bandAct Q false (A x)=S.moving (F*bandAct Q false Y*F) E 1 x from
      actualCroppedBandAct_moving X he z a b c d Y]
    exact actualCroppedBand_box S bgrid he.le
      (actualTransverseCrop_bounded E he.le a b c d) (bandAct Q false Y) hd 8 (by norm_num) τ ht u hu
      (fun p q hp hpE hpf hq hqE hqf=>actualTransverseCrop_span E he.le hab hcd p q hp hq hpf hqf)
  have hi:‖shellRead u τ (fun x=>bandAct Q false (A x))‖≤shellCost u*K*(8*√8*min δ τ*√τ):=by
    rw [hin]
    refine (shellRead_norm u τ (M:=K*(8*√8*min δ τ*√τ)) (fun x=>?_)).trans_eq (by ring_nf)
    exact (hOdd _ (actualNarrowWidths_pos hd (by positivity)) x).trans
      (mul_le_mul_of_nonneg_left (actualNarrowVolume hd ht) hK)
  have hc:‖bandAct Q true (shellRead u τ (fun x=>bandAct Q false (A x)))‖≤
    2*(spinCost z*√E)*(shellCost u*K*(8*√8*min δ τ*√τ)):=by
    refine (rotated_norm Q _ true).trans (mul_le_mul ?_ hi (norm_nonneg _) (by have:=spinCost_nonneg z;positivity))
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    simpa using X.fields.susy.realCut_bound z X.energy he (by norm_num:0<(1:ℝ))
  have hm:Q*Q+Q*Q=(2:ℂ) • (Q*Q):=(two_smul ℂ _).symm
  have hmix:=hreg.read_mixed hm u τ
  rw [←two_smul ℂ] at hmix
  have hcancel:=(smul_right_inj (by norm_num:(2:ℂ)≠0)).mp hmix
  rw [←hcancel,shell_derivative_norm hreg (hreg.derivative hm)
    (actualMovingNull S X.fields.susy X.energy he (by norm_num:0<(1:ℝ)) z
      (actualSpinRep S X.fields.susy he X.generators) (F*Y*F)) ht hg] at hc
  unfold actualNarrowShellCost
  have hs:0<Real.sqrt τ:=Real.sqrt_pos.2 ht
  change ‖shellRead g τ A‖≤_
  rw [←mul_div_assoc]
  apply (le_div_iff₀ hs).2
  apply le_of_mul_le_mul_left _ hs
  calc
    _ = (Real.sqrt τ*Real.sqrt τ)*‖shellRead g τ A‖:=by ring_nf
    _ = τ*‖shellRead g τ A‖:=by rw [Real.mul_self_sqrt ht.le]
    _ ≤ _ := hc
    _ = _ := by ring_nf

#print axioms XuGap.actualBandAct_sandwich
#print axioms XuGap.actualCroppedBandAct_moving
#print axioms XuGap.actualNarrowVolume
#print axioms XuGap.actualCropped_evenShell
end XuGap
