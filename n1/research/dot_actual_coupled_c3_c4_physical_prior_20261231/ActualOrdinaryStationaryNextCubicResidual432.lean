import ActualOrdinaryStationaryFullPhysicalJet432

noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators Matrix
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]

/-- Complete actual signed prior cubic, before any chosen finite
physical path prefix. Same prior source keys as full force. -/
def actualOrdinaryClassicalC3LeadingComplete432 {Key:Type}
    (record:Key→ActualOrdinaryClassicalC3Record N)(A:FirstStationaryPotential N):ℝ:=
  ∑' p:Key,∑ c:Fin 3→Fin 3,
    let r:=record p
    (r.coeff*r.tint c)*
      actualClassicalC3LinearSlot r A 0 (c 0)*
      actualClassicalC3LinearSlot r A 1 (c 1)*
      actualClassicalC3LinearSlot r A 2 (c 2)

/-- Actual signed cubic output action from TRUE cumulative Atr.
The stationary quadratic displacement drops by the full normal
equation, not from a vanishing nonlinearity. -/
def actualOrdinaryStationaryOutputCubic432 {Key:Type}
    (gaugeHs:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)
    (data:ActualOrdinaryStationaryPredictorData N M step.L step.J I)
    (cutF:Paper.Lattice N)(T:ActualStationaryPaperTree N)
    (record:Key→ActualOrdinaryClassicalC3Record N)
    (B:FirstStationaryPotential M):ℝ:=
  let A:=actualOrdinaryStationaryAtree gaugeHs step T B
  (∑ i:ActualOrdinaryStationaryRow N M,
    actualOrdinaryStationaryE1 gaugeHs step row data cutF A B i*
      actualOrdinaryStationaryE2 gaugeHs step row data cutF A B i)+
  actualOrdinaryClassicalC3LeadingComplete432 record A

/-- One direct actual finite normal-equation cancellation. Here a2
is a genuine active-coordinate vector but not assumed zero. Actual
normal equation is precisely the original (8.36) at cumulative Atr,
on the complete signed active tree rows. No generic SPD claim. -/
theorem actualOrdinaryStationaryCubicCrossZero432
    (gaugeHs:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)
    (data:ActualOrdinaryStationaryPredictorData N M step.L step.J I)
    (cutF:Paper.Lattice N)(T:ActualStationaryPaperTree N)
    (B:FirstStationaryPotential M)(a2:actualOrdinaryStationaryActive T→ℝ)
    (hnorm:∀j:actualOrdinaryStationaryActive T,
      (∑ i:ActualOrdinaryStationaryRow N M,
        actualOrdinaryStationaryLtree gaugeHs step row data cutF T i j*
        actualOrdinaryStationaryE1 gaugeHs step row data cutF
          (actualOrdinaryStationaryAtree gaugeHs step T B) B i)=0):
    (∑ i:ActualOrdinaryStationaryRow N M,
      actualOrdinaryStationaryE1 gaugeHs step row data cutF
        (actualOrdinaryStationaryAtree gaugeHs step T B) B i *
      (∑ j:actualOrdinaryStationaryActive T,
        actualOrdinaryStationaryLtree gaugeHs step row data cutF T i j*a2 j))=0:=by
  classical
  let E:=actualOrdinaryStationaryE1 gaugeHs step row data cutF
    (actualOrdinaryStationaryAtree gaugeHs step T B) B
  let L:=actualOrdinaryStationaryLtree gaugeHs step row data cutF T
  change (∑ i,E i*(∑ j,L i j*a2 j))=0
  calc
    _ = ∑ j,(∑ i,L i j*E i)*a2 j:=by
      simp_rw [Finset.mul_sum,Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by
      change (∑ j,(∑ i,actualOrdinaryStationaryLtree gaugeHs step row data cutF T i j*
        actualOrdinaryStationaryE1 gaugeHs step row data cutF
          (actualOrdinaryStationaryAtree gaugeHs step T B) B i)*a2 j)=0
      simp [hnorm]

/-- Literal outgoing positive gauge row constants, on the newly
appended ordinary gauge history. Not the occupied spin history. -/
def actualOrdinaryOutputRowView432 (row:ActualOrdinaryRowConstants):
    ActualOrdinaryRowConstants:=
  {row with σfine:=row.σout,cdfine:=row.cdout,fineRoot:=row.outRoot}

/-- Original complete output base homogeneous cubic. No noise row
in this term. The full H-average is once, at the actual output
center zero, with the outgoing gauge metric ell. -/
def actualOrdinaryOutputBaseCubic432
    (gaugeHs:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)(B:FirstStationaryPotential M):ℝ:=
  (∑ h:ActualOrdinaryStationaryChannel,
    let U:=actualOrdinarySignedPotential 0 h B
    let F1:=actualOrdinaryStationaryF1 U
    let F2:=actualOrdinaryStationaryF2 U
    let R:=actualOrdinaryOutputRowView432 row
    let E1:=actualOrdinaryStationaryEll0 (gaugeHs++[step]) R F1
    let E2:=fun p=>actualOrdinaryStationaryEll0 (gaugeHs++[step]) R F2 p+
      actualOrdinaryStationaryEll1 (gaugeHs++[step]) R U F1 p
    ∑ p:Paper.Lattice M×HistTwo×Fin 3,
      row.cdout*F1 p*F2 p+E1 p*E2 p)/
    (Fintype.card ActualOrdinaryStationaryChannel:ℝ)

/-- Actual next C3 signed residual. Lower degree matching and
physical joint stationary Ward justify the three-momentum Laurent
curvature lift, not an arbitrary fitted independent coefficient. -/
def actualOrdinaryNextCubicResidual432 {Key:Type}
    (gaugeHs:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)
    (data:ActualOrdinaryStationaryPredictorData N M step.L step.J I)
    (cutF:Paper.Lattice N)(T:ActualStationaryPaperTree N)
    (record:Key→ActualOrdinaryClassicalC3Record N)
    (B:FirstStationaryPotential M):ℝ:=
  actualOrdinaryStationaryOutputCubic432 gaugeHs step row data cutF T record B-
    actualOrdinaryOutputBaseCubic432 gaugeHs step row B

/-- Finite exactly Taylor-normalized three external physical
directions. Universal coefficient Ward and Fourier lifting are
separate actual source obligations. -/
def actualOrdinaryNextCubicPolarized432 {Key:Type}
    (gaugeHs:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)
    (data:ActualOrdinaryStationaryPredictorData N M step.L step.J I)
    (cutF:Paper.Lattice N)(T:ActualStationaryPaperTree N)
    (record:Key→ActualOrdinaryClassicalC3Record N)
    (B₁ B₂ B₃:FirstStationaryPotential M):ℝ:=
  let R:=actualOrdinaryNextCubicResidual432 gaugeHs step row data cutF T record
  (R (B₁+B₂+B₃)-R (B₁+B₂)-R (B₁+B₃)-R (B₂+B₃)+R B₁+R B₂+R B₃)/6

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOrdinaryStationaryCubicCrossZero432
