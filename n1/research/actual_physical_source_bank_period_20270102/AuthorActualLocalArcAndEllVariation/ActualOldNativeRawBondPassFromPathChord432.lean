import ActualOldNativeRawTransformedQChord432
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

theorem actualOldNativeOriginalRawBondPassFromPathChord432(hδQ:δQ≤1)
    (e:Link M.val)(ε:ℝ)(hε:0≤ε)(hsmall:3*ε<1)(hpass:3*ε<δF)
    (hpair:∀y∈({e.1,advance e.1 e.2}:Finset (Site M.val)),∀i j o,chord (rawPair432 G Ug y i j o)≤ε)
    (hroot:∀y∈({e.1,advance e.1 e.2}:Finset (Site M.val)),∀i o,chord (rawRoot432 G Ug y i o)≤ε)
    (hline:∀j:TagB,chord (signedTransport Ug ((G).site e.1 ((G).sampleLeft e j)) (List.replicate step.L (.inl e.2)))≤ε):
    (25*ε)^2/2<δQ→ rawBondOK432 G U a e:=by
  intro hBond
  classical
  have hF:∀y∈({e.1,advance e.1 e.2}:Finset (Site M.val)),∀i:I,chord ((H) y i)≤12*ε:=by
    intro y hy
    exact actualOldNativeOriginalFrameGaugeChord432 (hNM:=hNM) T axialDecode member decode δF δQ Cn g U a y ε hε
      hsmall
      (actualOldRawSitePassWeakPaths432 G Ug y ε hpass (hpair y hy) (hroot y hy))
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
    have hline':=hline j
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

  have hObj:actualObjective Xg w 1≤(25*ε)^2:=by
    unfold actualObjective
    rw [←one_mul ((25*ε)^2),←hs,Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j _
    rw [one_mul,chordInv]
    exact mul_le_mul_of_nonneg_left ((sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).2 (hXg j)) (hw j)
  apply (rawBondOKActualCost432 G U a e hδQ).2
  refine ⟨l⁻¹*r,?_⟩
  have he:=actualOldNativeBondObjectiveGauge432 X Xg w l r (l⁻¹*r) (fun _=>rfl)
  rw [show l*(l⁻¹*r)*r⁻¹=1 by group] at he
  change actualObjective X w (l⁻¹*r)/2<δQ
  rw [←he]
  exact (div_le_div_of_nonneg_right hObj (by norm_num)).trans_lt hBond
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeOriginalRawBondPassFromPathChord432
