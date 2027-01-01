import ActualOldNativeRawFrameBondGauge432
import ActualOldRawBondPhysicalSineJetAndChord432
/-! Direct bound on the gauge transform of the original selected compact
raw Q. No local Hessian, no re-evaluated selected minimizer equality. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualRepairCompatiblePair851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualNativeQuaternionChord851
  XuGap.ActualPredictorTrueMean851 XuGap.ActualFrameRowMinimizer851
  XuGap.ActualRepairPathCompatibility851 XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualNativeGroupedPathPrice851 XuGap.ActualNativeSignedPathStokes948
open scoped BigOperators
noncomputable section
variable {A:Type}[Fintype A]
theorem actualOldWeakMeanMinChord432(X:A→SU2)(w:A→ℝ)(hw:∀j,0≤w j)(hs:∑j,w j=1)
    (q:SU2)(hmin:∀p,actualObjective X w q≤actualObjective X w p)
    (s:ℝ)(hs0:0≤s)(hX:∀j,chord (X j)≤s):chord q≤2*s:=by
  by_contra! hbad
  have hcz:0≤chord q-s:=by linarith
  have hres:∀j,chord q-s≤chord (q*(X j)⁻¹):=by
    intro j
    have hh:=nativeChordMul (q*(X j)⁻¹) (X j)
    rw [show (q*(X j)⁻¹)*(X j)=q by group] at hh
    linarith [hX j]
  have hl:(chord q-s)^2≤actualObjective X w q:=by
    unfold actualObjective
    rw [←one_mul ((chord q-s)^2),←hs,Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j _
    exact mul_le_mul_of_nonneg_left ((sq_le_sq₀ hcz (Real.sqrt_nonneg _)).2 (hres j)) (hw j)
  have hupper:actualObjective X w 1≤s^2:=by
    unfold actualObjective
    rw [←one_mul (s^2),←hs,Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j _
    rw [one_mul,chordInv]
    exact mul_le_mul_of_nonneg_left ((sq_le_sq₀ (Real.sqrt_nonneg _) hs0).2 (hX j)) (hw j)
  have hlt:s^2<(chord q-s)^2:=(sq_lt_sq₀ hs0 hcz).2 (by linarith)
  exact (not_lt_of_ge ((hl.trans (hmin 1)).trans hupper)) hlt

variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
local instance : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:Site M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)(decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ Cn:ℝ)
local notation "G" => actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
variable (g:Site N.val→SU2)(U:Config N.val)(a:Site M.val→TagA)
local notation "Ug"=>actualOldLocalGaugeField432 g U
local notation "H"=>fun (y:Site M.val) (i:I)=>actualOldNativeSharedRawFrameGauge432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
  g y (rawSelectedFrame432 G U a y) i
local notation "rev"=>actualOldNativeRawReverseOrderEquiv432

theorem actualOldNativeOriginalFrameGaugeChord432(y:Site M.val)(ε:ℝ)(hε:0≤ε)(hsmall:3*ε<1)
    (hpass:rawSiteOK432 G Ug y)
    (hweak:∀i j o,chord (rawPair432 G Ug y i j o)≤ε):
    ∀i:I,chord ((H) y i)≤12*ε:=by
  classical
  have hp:rawSiteOK432 G U y:=(actualOldNativeSharedRawSiteOKGauge432 (hNM:=hNM) T axialDecode member decode δF δQ Cn g U y).1 hpass
  let h:=actualOldNativeSharedRawFrameGauge432 (hNM:=hNM) T axialDecode member decode δF δQ Cn g y
    (rawRootedMin432 G U y)
  have hC:=actualOldNativeSharedRawRootedMinGaugeCandidate432 (hNM:=hNM) T axialDecode member decode δF δQ Cn g U y
  let w:=actualOldUniformReference432 FrameOrder
  have hw:∀o,0≤w o:=actualOldUniformReferenceNonneg432 _
  have hs:∑o,w o=1:=actualOldUniformReferenceUnit432 _
  obtain ⟨x0,hx⟩:=actualRowPointwiseCluster (rawPair432 G Ug y) w hw hs rev
    (actualOldNativeSharedRawPairReverse432 (hNM:=hNM) T axialDecode member decode δF δQ Cn Ug y)
    (fun _=>rfl)
    (actualOldNativeSharedRawPairSelf432 (hNM:=hNM) T axialDecode member decode δF δQ Cn Ug y)
    h hC.2 ε hε hsmall hweak
  have hroot:=hx T.r0
  have hr:h T.r0=1:=hC.1
  rw [hr,one_mul,chordInv] at hroot
  intro i
  have hh:=nativeChordMul (h i*(h x0)⁻¹) (h x0)
  rw [show (h i*(h x0)⁻¹)*(h x0)=h i by group] at hh
  change chord (actualOldNativeSharedRawFrameGauge432 (hNM:=hNM) T axialDecode member decode δF δQ Cn g y (rawSelectedFrame432 G U a y) i)≤_
  unfold rawSelectedFrame432
  simp only [if_pos hp]
  change chord (h i)≤_
  linarith [hx i]

theorem actualOldNativeOriginalRawTransformedQChord432(b:Link M.val→TagB)(hδQ:δQ≤1)
    (e:Link M.val)(K:ℕ)(δ:ℝ)(hδ:0≤δ)(hsmall:3*(K:ℝ)*δ<1)
    (hpass:3*(K:ℝ)*δ<δF)(hL:step.L≤K)
    (hPLen:∀i j o,(actualOrderedLiftRoute o (T.lift j-T.lift i)).length≤K)
    (hRLen:∀i o,(actualOrderedLiftRoute o (T.lift i)).length≤K)
    (hPRead:∀y∈({e.1,advance e.1 e.2}:Finset (Site M.val)),∀i j o,∀f∈actualRouteReads
      ((G).site y i) ((G).pairPath y i j o),chord (Ug f)≤δ)
    (hRRead:∀y∈({e.1,advance e.1 e.2}:Finset (Site M.val)),∀i o,∀f∈actualRouteReads
      ((G).site y ((G).root y)) ((G).rootPath y i o),chord (Ug f)≤δ)
    (hSRead:∀j:TagB,∀f∈actualRouteReads ((G).site e.1 ((G).sampleLeft e j))
      (List.replicate step.L (.inl e.2)),chord (Ug f)≤δ):
    chord (g (fineCenter step.L step.hL hNM e.1)*rawPredictor432 G U a b hδQ e*
      (g (fineCenter step.L step.hL hNM (advance e.1 e.2)))⁻¹)≤50*(K:ℝ)*δ:=by
  classical
  let ε:ℝ:=(K:ℝ)*δ
  have hε:0≤ε:=by positivity
  have hpair:∀y∈({e.1,advance e.1 e.2}:Finset (Site M.val)),∀i j o,chord (rawPair432 G Ug y i j o)≤ε:=by
    intro y hy i j o
    unfold rawPair432
    exact (actualOldLocalWeakRouteChord432 _ _ _ δ hδ (hPRead y hy i j o)).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hPLen i j o) hδ)
  have hroot:∀y∈({e.1,advance e.1 e.2}:Finset (Site M.val)),∀i o,chord (rawRoot432 G Ug y i o)≤ε:=by
    intro y hy i o
    unfold rawRoot432
    exact (actualOldLocalWeakRouteChord432 _ _ _ δ hδ (hRRead y hy i o)).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hRLen i o) hδ)
  have hF:∀y∈({e.1,advance e.1 e.2}:Finset (Site M.val)),∀i:I,chord ((H) y i)≤12*ε:=by
    intro y hy
    exact actualOldNativeOriginalFrameGaugeChord432 (hNM:=hNM) T axialDecode member decode δF δQ Cn g U a y ε hε
      (by simpa [ε,mul_assoc] using hsmall)
      (actualOldRawSitePassWeakPaths432 G Ug y ε (by change 3*ε<δF; simpa [ε,mul_assoc] using hpass) (hpair y hy) (hroot y hy))
      (hpair y hy)
  let l:=g ((G).site e.1 ((G).root e.1))
  let r:=g ((G).site (advance e.1 e.2) ((G).root (advance e.1 e.2)))
  let X:=rawConnector432 G U a e
  let Xg:=fun j:TagB=>l*X j*r⁻¹
  have hXg:∀j:TagB,chord (Xg j)≤25*ε:=by
    intro j
    have hh:Xg j= (H) e.1 ((G).sampleLeft e j)*
      signedTransport Ug ((G).site e.1 ((G).sampleLeft e j)) (List.replicate step.L (.inl e.2))*
      ((H) (advance e.1 e.2) ((G).sampleRight e j))⁻¹:=by
      unfold Xg X rawConnector432 actualOldNativeSharedRawFrameGauge432 l r
      rw [actualOldLocalGaugeTransport432]
      rw [show (G).L=step.L from rfl,actualOldNativeSharedRawLineEndpoint432 (hNM:=hNM) T axialDecode member decode δF δQ Cn e j]
      group
    rw [hh]
    have hline:=actualOldLocalWeakRouteChord432 Ug _ _ δ hδ (hSRead j)
    have hline':chord (signedTransport Ug ((G).site e.1 ((G).sampleLeft e j)) (List.replicate step.L (.inl e.2)))≤ε:=
      hline.trans (mul_le_mul_of_nonneg_right (by simpa using (show (step.L:ℝ)≤K by exact_mod_cast hL)) hδ)
    have h1:=nativeChordMul ((H) e.1 ((G).sampleLeft e j))
      (signedTransport Ug ((G).site e.1 ((G).sampleLeft e j)) (List.replicate step.L (.inl e.2)))
    have h2:=nativeChordMul ((H) e.1 ((G).sampleLeft e j)*
      signedTransport Ug ((G).site e.1 ((G).sampleLeft e j)) (List.replicate step.L (.inl e.2)))
      ((H) (advance e.1 e.2) ((G).sampleRight e j))⁻¹
    rw [chordInv] at h2
    linarith [hF e.1 (by simp) ((G).sampleLeft e j),hF (advance e.1 e.2) (by simp) ((G).sampleRight e j)]
  let w:=rawBondWeight432 G e
  have hw:∀j,0≤w j:=rawBondWeightNonneg432 G e
  have hs:∑j,w j=1:=rawBondWeightUnit432 G e
  let p:=rawPredictor432 G U a b hδQ e
  have hc:chord (l*p*r⁻¹)≤50*ε:=by
    by_cases hpass:rawBondOK432 G U a e
    · have hmin:∀q:SU2,actualObjective X w p≤actualObjective X w q:=by
        intro q
        unfold p rawPredictor432 rawSelectedBond432
        rw [dif_pos hpass]
        exact (actualUniqueMean X w hs (rawBondOKNonzero432 G U a e hδQ hpass) q).1
      have hmg:∀q:SU2,actualObjective Xg w (l*p*r⁻¹)≤actualObjective Xg w q:=by
        intro q
        have h1:=actualOldNativeBondObjectiveGauge432 X Xg w l r p (fun _=>rfl)
        have h2:=actualOldNativeBondObjectiveGauge432 X Xg w l r (l⁻¹*q*r) (fun _=>rfl)
        rw [show l*(l⁻¹*q*r)*r⁻¹=q by group] at h2
        rw [h1,h2]
        exact hmin _
      have hh:=actualOldWeakMeanMinChord432 Xg w hw hs _ hmg (25*ε) (by positivity) hXg
      linarith
    · unfold p rawPredictor432 rawSelectedBond432
      rw [dif_neg hpass]
      change chord (Xg (b e))≤50*ε
      linarith [hXg (b e)]
  unfold l r at hc
  rw [actualOldNativeSharedRawRootRead432 (hNM:=hNM) T axialDecode member decode δF δQ Cn e.1,
    actualOldNativeSharedRawRootRead432 (hNM:=hNM) T axialDecode member decode δF δQ Cn (advance e.1 e.2)] at hc
  simpa [p,ε,mul_assoc] using hc
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldWeakMeanMinChord432
#print axioms Step17Source.Occupied.Marked.actualOldNativeOriginalRawTransformedQChord432
