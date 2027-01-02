import ActualOldNativeSameBorelSelectedDQGauge432
import ActualOldNativeRawGaugeGeometry432
/-! The exact original Borel-selected physical frame log is small with
the actual local weak pair chord cap, rather than the fixed fallback
threshold. The same log in the actual weak gauge has a uniform
three-color rotation bound. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualRepairCompactAngle851
  XuGap.ActualFrameRowMinimizer851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativePathEdit948 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualRepairCompatiblePair851 XuGap.ActualRepairPathCompatibility851
open scoped Matrix BigOperators Matrix.Norms.Operator
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4000
set_option maxHeartbeats 1500000
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {N M:ℕ+}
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

include axialDecode member decode δF δQ Cn in
theorem actualOldSameBorelWeakBasedChordGauge432(g:Site N.val→SU2)(U:Config N.val)(y:Site M.val)
    (i j:I)(o:FrameOrder):
    chord (actualOldOrderedCompactBasedPair432 (actualOldLocalGaugeField432 g U)
      (actualOrderedFrameTable (fineCenter step.L step.hL hNM y) T.lift (T.order y)) i j o)=
    chord (actualOldOrderedCompactBasedPair432 U
      (actualOrderedFrameTable (fineCenter step.L step.hL hNM y) T.lift (T.order y)) i j o):=by
  simp_rw [actualOldNativeRawBasedPairRead432 (hNM:=hNM) T axialDecode member decode δF δQ Cn]
  let σ:=T.order y
  change chord (rawRoot432 G (actualOldLocalGaugeField432 g U) y i σ*
      rawPair432 G (actualOldLocalGaugeField432 g U) y i j o*
      (rawRoot432 G (actualOldLocalGaugeField432 g U) y j σ)⁻¹)=
      chord (rawRoot432 G U y i σ*rawPair432 G U y i j o*(rawRoot432 G U y j σ)⁻¹)
  rw [actualOldNativeSharedRawRootGauge432,actualOldNativeSharedRawPairGauge432,
    actualOldNativeSharedRawRootGauge432]
  have he:(g ((G).site y ((G).root y))*rawRoot432 G U y i σ*(g ((G).site y i))⁻¹)*
    (g ((G).site y i)*rawPair432 G U y i j o*(g ((G).site y j))⁻¹)*
    (g ((G).site y ((G).root y))*rawRoot432 G U y j σ*(g ((G).site y j))⁻¹)⁻¹=
    g ((G).site y ((G).root y))*
    (rawRoot432 G U y i σ*rawPair432 G U y i j o*(rawRoot432 G U y j σ)⁻¹)*
    (g ((G).site y ((G).root y)))⁻¹:=by group
  rw [he,chordConj]

theorem actualOldFrameLogGaugeSupBound432(u:SU2)(z:FrameVec I)(R:ℝ)(hR:0≤R)
    (hz:∀p:FrameSlot I,|z p|≤R):‖actualOldFrameLogGauge432 u z‖≤3*R:=by
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0≤3*R)).2
  intro p
  change |actualOldRootColorRotate432 u (fun c=>z (p.1,c)) p.2|≤3*R
  let w:=fun c:Fin 3=>z (p.1,c)
  have hsum:∑c:Fin 3,(w c)^2≤3*R^2:=by
    calc
      _≤∑c:Fin 3,R^2:=Finset.sum_le_sum (fun c _=>by
        have h:=hz (p.1,c)
        have hh:|w c|≤R:=h
        rw [←sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hh 2)
      _=_:=by simp
  have hsq: (actualOldRootColorRotate432 u w p.2)^2≤3*R^2:=by
    calc
      _≤∑c:Fin 3,(actualOldRootColorRotate432 u w c)^2:=Finset.single_le_sum (fun _ _=>sq_nonneg _) (Finset.mem_univ p.2)
      _=∑c:Fin 3,(w c)^2:=actualOldAdjColorNorm432 u w
      _≤_:=hsum
  rw [←sq_abs] at hsq
  nlinarith [abs_nonneg (actualOldRootColorRotate432 u w p.2)]

include axialDecode member decode δF δQ Cn in
theorem actualOldSameBorelWeakLogCap432(g:Site N.val→SU2)(U:Config N.val)(y:Site M.val)(ε:ℝ)
    (hε:0≤ε)(hsmall:ε≤actualOldNativeUniformDeltaF432)
    (hW:∀i j o,chord (actualOldOrderedCompactBasedPair432 (actualOldLocalGaugeField432 g U)
      (actualOrderedFrameTable (fineCenter step.L step.hL hNM y) T.lift (T.order y)) i j o)≤ε):
    ‖actualOldFrameLogGauge432 (g (fineCenter step.L step.hL hNM y))
      (actualOldNativeSameBorelFrameRead432 (hNM:=hNM) T U y)‖≤3*actualOldNativeUniformLogBound432 ε:=by
  let Wb:=actualOldOrderedCompactBasedPair432 U (actualOrderedFrameTable (fineCenter step.L step.hL hNM y) T.lift (T.order y))
  let B:=actualOldNativeSameBorelFrameBank432 (hNM:=hNM) T y
  have hW0:∀i j o,chord (Wb i j o)≤ε:=by
    intro i j o
    exact (actualOldSameBorelWeakBasedChordGauge432 (hNM:=hNM) T axialDecode member decode δF δQ Cn g U y i j o) ▸ hW i j o
  have hrev:∀i j o,Wb j i (actualOldNativeRawReverseOrderEquiv432 o)=(Wb i j o)⁻¹:=by
    dsimp [Wb]
    intro i j o
    simp_rw [actualOldNativeRawBasedPairRead432 (hNM:=hNM) T axialDecode member decode δF δQ Cn]
    rw [actualOldNativeSharedRawPairReverse432 (hNM:=hNM) T axialDecode member decode δF δQ Cn U y]
    group
  have hself:∀i o,Wb i i o=1:=by
    dsimp [Wb]
    intro i o
    simp_rw [actualOldNativeRawBasedPairRead432 (hNM:=hNM) T axialDecode member decode δF δQ Cn]
    rw [actualOldNativeSharedRawPairSelf432 (hNM:=hNM) T axialDecode member decode δF δQ Cn U y]
    group
  have hs:=actualOldNativeUniformThresholdSpec432
  obtain ⟨hsm,hερ,hBρ,hBπ⟩:=hs.2.2.1 ε hε hsmall
  have hh:=actualOldNativeChosenBasedLogUniformH432 U (fineCenter step.L step.hL hNM y) T.lift (T.order y) T.r0 ε
    hε actualOldNativeUniformRho432 hsm hερ hBρ hBπ (hs.2.2.2 I) hrev hself hW0
    (B.h U) (B.c (B.h U)) (B.hmin U) (B.cmin (B.h U))
  exact actualOldFrameLogGaugeSupBound432 _ _ _ (actualOldNativeUniformLogBoundNonneg432 ε hε) hh.1
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldSameBorelWeakLogCap432
