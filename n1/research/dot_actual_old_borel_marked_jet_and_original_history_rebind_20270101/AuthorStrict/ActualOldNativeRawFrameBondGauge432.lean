import ActualOldNativeRawBasedMinUnique432
import ActualOldNativeRawTaggedPredictorCore432
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedPathStokes948
  XuGap.ActualNativePathEdit948 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.ActualRepairCompatiblePair851
  XuGap.ActualRepairPathCompatibility851 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualFrameRowMinimizer851 XuGap.ActualPredictorTrueMean851
  XuGap.ActualFrameCompletedProjector851 XuGap.ActualNativePathJetPrice851
open scoped BigOperators Matrix Matrix.Norms.Operator NNReal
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
def actualOldNativeSharedRawFrameGauge432(g:Site N.val→SU2)(y:Site M.val)(h:I→SU2):I→SU2:=
  fun i=>g ((G).site y ((G).root y))*h i*(g ((G).site y i))⁻¹

theorem actualOldNativeSharedRawCostGauge432(g:Site N.val→SU2)(U:Config N.val)(y:Site M.val)(h:I→SU2):
    totalCost (rawPair432 G (actualOldLocalGaugeField432 g U) y) (actualOldUniformReference432 FrameOrder)
      (actualOldNativeSharedRawFrameGauge432 (hNM:=hNM) T axialDecode member decode δF δQ Cn g y h)=
    totalCost (rawPair432 G U y) (actualOldUniformReference432 FrameOrder) h:=by
  unfold totalCost pairCost
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro o _
  rw [actualOldNativeSharedRawPairGauge432]
  unfold actualOldNativeSharedRawFrameGauge432
  have he:(g ((G).site y ((G).root y))*h i*(g ((G).site y i))⁻¹)*
      (g ((G).site y i)*rawPair432 G U y i j o*(g ((G).site y j))⁻¹)*
      (g ((G).site y ((G).root y))*h j*(g ((G).site y j))⁻¹)⁻¹=
      g ((G).site y ((G).root y))*(h i*rawPair432 G U y i j o*(h j)⁻¹)*
      (g ((G).site y ((G).root y)))⁻¹:=by group
  rw [he,chordConj]
theorem actualOldNativeSharedRawRootedMinGaugeCandidate432(g:Site N.val→SU2)(U:Config N.val)(y:Site M.val):
    let h:=actualOldNativeSharedRawFrameGauge432 (hNM:=hNM) T axialDecode member decode δF δQ Cn g y
      (rawRootedMin432 G U y)
    h T.r0=1∧
    ∀f:I→SU2,totalCost (rawPair432 G (actualOldLocalGaugeField432 g U) y)
      (actualOldUniformReference432 FrameOrder) h≤totalCost (rawPair432 G (actualOldLocalGaugeField432 g U) y)
      (actualOldUniformReference432 FrameOrder) f:=by
  dsimp only
  constructor
  · unfold actualOldNativeSharedRawFrameGauge432
    have hr:rawRootedMin432 G U y T.r0=1:=rawRootedMinRoot432 G U y
    rw [hr,mul_one]
    change g ((G).site y T.r0)*(g ((G).site y T.r0))⁻¹=1
    group
  · intro f
    let f0:=fun i=> (g ((G).site y ((G).root y)))⁻¹*f i*g ((G).site y i)
    have hf:actualOldNativeSharedRawFrameGauge432 (hNM:=hNM) T axialDecode member decode δF δQ Cn g y f0=f:=by
      funext i
      unfold actualOldNativeSharedRawFrameGauge432 f0
      group
    rw [←hf,actualOldNativeSharedRawCostGauge432,actualOldNativeSharedRawCostGauge432]
    exact rawRootedMinCost432 G U y f0

theorem actualOldNativeSharedRawSelectedFrameGauge432(g:Site N.val→SU2)(U:Config N.val)(a:Site M.val→TagA)(y:Site M.val)
    (hUnique:rawSiteOK432 G (actualOldLocalGaugeField432 g U) y→
      ∀h k:I→SU2,h T.r0=1→k T.r0=1→
      (∀q,totalCost (rawPair432 G (actualOldLocalGaugeField432 g U) y) (actualOldUniformReference432 FrameOrder) h≤
        totalCost (rawPair432 G (actualOldLocalGaugeField432 g U) y) (actualOldUniformReference432 FrameOrder) q)→
      (∀q,totalCost (rawPair432 G (actualOldLocalGaugeField432 g U) y) (actualOldUniformReference432 FrameOrder) k≤
        totalCost (rawPair432 G (actualOldLocalGaugeField432 g U) y) (actualOldUniformReference432 FrameOrder) q)→h=k)
    (i:I):
    rawSelectedFrame432 G (actualOldLocalGaugeField432 g U) a y i=
      g ((G).site y ((G).root y))*rawSelectedFrame432 G U a y i*(g ((G).site y i))⁻¹:=by
  classical
  by_cases pass:rawSiteOK432 G (actualOldLocalGaugeField432 g U) y
  · have hp:rawSiteOK432 G U y:=(actualOldNativeSharedRawSiteOKGauge432 (hNM:=hNM) T axialDecode member decode δF δQ Cn g U y).1 pass
    have hC:=actualOldNativeSharedRawRootedMinGaugeCandidate432 (hNM:=hNM) T axialDecode member decode δF δQ Cn g U y
    have he:=hUnique pass (rawRootedMin432 G (actualOldLocalGaugeField432 g U) y)
      (actualOldNativeSharedRawFrameGauge432 (hNM:=hNM) T axialDecode member decode δF δQ Cn g y (rawRootedMin432 G U y))
      (rawRootedMinRoot432 G _ y) hC.1 (rawRootedMinCost432 G _ y) hC.2
    simp only [rawSelectedFrame432,if_pos pass,if_pos hp]
    exact congrFun he i
  · have hp:¬rawSiteOK432 G U y:=fun h=>pass ((actualOldNativeSharedRawSiteOKGauge432 (hNM:=hNM) T axialDecode member decode δF δQ Cn g U y).2 h)
    simp only [rawSelectedFrame432,if_neg pass,if_neg hp]
    exact actualOldNativeSharedRawAxialGauge432 (hNM:=hNM) T axialDecode member decode δF δQ Cn g U y (a y) i

theorem actualOldNativeSharedRawConnectorGauge432(g:Site N.val→SU2)(U:Config N.val)(a:Site M.val→TagA)
    (e:Link M.val)
    (hL:∀i:I,rawSelectedFrame432 G (actualOldLocalGaugeField432 g U) a e.1 i=
      g ((G).site e.1 ((G).root e.1))*rawSelectedFrame432 G U a e.1 i*(g ((G).site e.1 i))⁻¹)
    (hR:∀i:I,rawSelectedFrame432 G (actualOldLocalGaugeField432 g U) a (advance e.1 e.2) i=
      g ((G).site (advance e.1 e.2) ((G).root (advance e.1 e.2)))*
      rawSelectedFrame432 G U a (advance e.1 e.2) i*(g ((G).site (advance e.1 e.2) i))⁻¹)
    (b:TagB):
    rawConnector432 G (actualOldLocalGaugeField432 g U) a e b=
      g ((G).site e.1 ((G).root e.1))*rawConnector432 G U a e b*
        (g ((G).site (advance e.1 e.2) ((G).root (advance e.1 e.2))))⁻¹:=by
  unfold rawConnector432
  rw [hL,hR,actualOldLocalGaugeTransport432]
  rw [show (G).L=step.L from rfl,actualOldNativeSharedRawLineEndpoint432 (hNM:=hNM) T axialDecode member decode δF δQ Cn e b]
  group

theorem actualOldNativeBondObjectiveGauge432 {A:Type}[Fintype A]
    (X X':A→SU2)(w:A→ℝ)(l r q:SU2)
    (h:∀j,X' j=l*X j*r⁻¹):actualObjective X' w (l*q*r⁻¹)=actualObjective X w q:=by
  unfold actualObjective
  apply Finset.sum_congr rfl
  intro j _
  rw [h]
  rw [show (l*q*r⁻¹)*(l*X j*r⁻¹)⁻¹=l*(q*(X j)⁻¹)*l⁻¹ by group,chordConj]

theorem actualOldNativeSharedRawBondGauge432(g:Site N.val→SU2)(U:Config N.val)(a:Site M.val→TagA)
    (b:Link M.val→TagB)(hδ:(G).δQ≤1)(e:Link M.val)
    (h:∀j:TagB,rawConnector432 G (actualOldLocalGaugeField432 g U) a e j=
      g ((G).site e.1 ((G).root e.1))*rawConnector432 G U a e j*
        (g ((G).site (advance e.1 e.2) ((G).root (advance e.1 e.2))))⁻¹):
    rawPredictor432 G (actualOldLocalGaugeField432 g U) a b hδ e=
      g ((G).site e.1 ((G).root e.1))*rawPredictor432 G U a b hδ e*
        (g ((G).site (advance e.1 e.2) ((G).root (advance e.1 e.2))))⁻¹:=by
  classical
  let l:=g ((G).site e.1 ((G).root e.1))
  let r:=g ((G).site (advance e.1 e.2) ((G).root (advance e.1 e.2)))
  let X:=rawConnector432 G U a e
  let X':=rawConnector432 G (actualOldLocalGaugeField432 g U) a e
  let w:=rawBondWeight432 G e
  have hc:∀j,X' j=l*X j*r⁻¹:=h
  have cost:∀q:SU2,actualObjective X' w (l*q*r⁻¹)=actualObjective X w q:=fun q=>
    actualOldNativeBondObjectiveGauge432 X X' w l r q hc
  have pass:rawBondOK432 G (actualOldLocalGaugeField432 g U) a e↔rawBondOK432 G U a e:=by
    rw [rawBondOKActualCost432 G _ a e hδ,rawBondOKActualCost432 G U a e hδ]
    constructor
    · rintro ⟨q,hq⟩
      refine ⟨l⁻¹*q*r,?_⟩
      have he:=cost (l⁻¹*q*r)
      rw [show l*(l⁻¹*q*r)*r⁻¹=q by group] at he
      rw [←he]
      exact hq
    · rintro ⟨q,hq⟩
      exact ⟨l*q*r⁻¹,by rw [cost];exact hq⟩
  by_cases p:rawBondOK432 G U a e
  · have p':rawBondOK432 G (actualOldLocalGaugeField432 g U) a e:=pass.2 p
    let q:=normalizedGroup (rawBondAverage432 G U a e) (rawBondOKNonzero432 G U a e hδ p)
    let q':=normalizedGroup (rawBondAverage432 G (actualOldLocalGaugeField432 g U) a e)
      (rawBondOKNonzero432 G _ a e hδ p')
    have h1:=actualUniqueMean X w (rawBondWeightUnit432 G e)
      (rawBondOKNonzero432 G U a e hδ p) (l⁻¹*q'*r)
    have h2:=actualUniqueMean X' w (rawBondWeightUnit432 G e)
      (rawBondOKNonzero432 G _ a e hδ p') (l*q*r⁻¹)
    have hh:=cost (l⁻¹*q'*r)
    rw [show l*(l⁻¹*q'*r)*r⁻¹=q' by group] at hh
    have hEq:actualObjective X' w (l*q*r⁻¹)=actualObjective X' w q':=by
      apply le_antisymm
      · rw [cost,hh];exact h1.1
      · exact h2.1
    have hq:=h2.2 hEq
    unfold rawPredictor432 rawSelectedBond432
    rw [dif_pos p',dif_pos p]
    exact hq.symm
  · have p':¬rawBondOK432 G (actualOldLocalGaugeField432 g U) a e:=fun hp=>p (pass.1 hp)
    unfold rawPredictor432 rawSelectedBond432
    rw [dif_neg p',dif_neg p]
    exact h (b e)

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeSharedRawSelectedFrameGauge432
#print axioms Step17Source.Occupied.Marked.actualOldNativeSharedRawBondGauge432
