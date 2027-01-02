import Step05ActualNativePriorBankMultivarFour432
import Step05ActualNativeFineMultivarScalarSmoothFour432

/-! The original inherited complete C3 and C4 signed physical actions
are C4 in the real finite chart and restrict to their exact old radial
source. Every signed channel is the original physical linear read. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators ContDiff Topology Matrix.Norms.L2Operator
variable (N:ℕ+)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local notation "V" => RawTopPhysicalPotential432 N.val

theorem rawTopNativePhysicalFrameScale432(A:V)(s:ℝ):
    rawTopPhysicalRealFrame432 (s•A) 1=rawTopPhysicalRealFrame432 A s:=by
  funext e
  unfold rawTopPhysicalRealFrame432
  congr 1
  funext c
  simp [Pi.smul_apply]

theorem rawTopNativeActualC3PriorValueScale432(bank:RawTopDirectC3Bank432)(A:V)(s:ℝ):
    rawTopActualC3PriorValue432 N bank (s•A) 1=rawTopActualC3PriorValue432 N bank A s:=by
  unfold rawTopActualC3PriorValue432 rawTopWeightedMonomialValue432 rawTopActualC3Monomial432 rawTopActualC3LeafValue432 rawTopRealCovFaceValue432
  simp_rw [rawTopNativePhysicalFrameScale432]

theorem rawTopNativeActualC4PriorValueScale432(bank:RawTopDirectC4Bank432)(A:V)(s:ℝ):
    rawTopActualC4PriorValue432 N bank (s•A) 1=rawTopActualC4PriorValue432 N bank A s:=by
  unfold rawTopActualC4PriorValue432 rawTopWeightedMonomialValue432 rawTopActualC4Monomial432 rawTopActualC4LeafValue432 rawTopRealCovFaceValue432
  simp_rw [rawTopNativePhysicalFrameScale432]

theorem rawTopNativeActualSignedC3PriorScale432(bank:RawTopDirectC3Bank432)(cut center:RawTopOrdinaryCoordinate432 N)(A:V)(s:ℝ):
    rawTopActualSignedPriorValue432 N (rawTopActualC3PriorValue432 N bank) cut center (s•A) 1=
      rawTopActualSignedPriorValue432 N (rawTopActualC3PriorValue432 N bank) cut center A s:=by
  unfold rawTopActualSignedPriorValue432
  apply congrArg (fun z:ℝ=>z/(Fintype.card RawTopOrdinarySignedChannel432:ℝ))
  apply Finset.sum_congr rfl
  intro c _
  let L:=rawTopNativeSignedFinePotentialCLM432 N cut center c
  change rawTopActualC3PriorValue432 N bank (L (s•A)) 1=rawTopActualC3PriorValue432 N bank (L A) s
  rw [map_smul,rawTopNativeActualC3PriorValueScale432]

theorem rawTopNativeActualSignedC4PriorScale432(bank:RawTopDirectC4Bank432)(cut center:RawTopOrdinaryCoordinate432 N)(A:V)(s:ℝ):
    rawTopActualSignedPriorValue432 N (rawTopActualC4PriorValue432 N bank) cut center (s•A) 1=
      rawTopActualSignedPriorValue432 N (rawTopActualC4PriorValue432 N bank) cut center A s:=by
  unfold rawTopActualSignedPriorValue432
  apply congrArg (fun z:ℝ=>z/(Fintype.card RawTopOrdinarySignedChannel432:ℝ))
  apply Finset.sum_congr rfl
  intro c _
  let L:=rawTopNativeSignedFinePotentialCLM432 N cut center c
  change rawTopActualC4PriorValue432 N bank (L (s•A)) 1=rawTopActualC4PriorValue432 N bank (L A) s
  rw [map_smul,rawTopNativeActualC4PriorValueScale432]

theorem rawTopNativeActualSignedC3PriorMultivarFour432(bank:RawTopDirectC3Bank432)(cut center:RawTopOrdinaryCoordinate432 N)
    (u:ℝ)(hu:0<u)(hBank:rawTopActualC3PriorWeighted432 bank u):
    ContDiffAt ℝ 4 (fun A:V=>rawTopActualSignedPriorValue432 N (rawTopActualC3PriorValue432 N bank) cut center A 1) 0:=by
  unfold rawTopActualSignedPriorValue432
  apply ContDiffAt.div_const
  apply ContDiffAt.sum
  intro c _
  let L:=rawTopNativeSignedFinePotentialCLM432 N cut center c
  have hh:ContDiffAt ℝ 4 (fun A:V=>rawTopActualC3PriorValue432 N bank A 1) (L 0):=by
    simpa using rawTopNativeActualC3PriorMultivarFour432 N bank u hu hBank
  exact hh.comp 0 L.contDiff.contDiffAt

theorem rawTopNativeActualSignedC4PriorMultivarFour432(bank:RawTopDirectC4Bank432)(cut center:RawTopOrdinaryCoordinate432 N)
    (u:ℝ)(hu:0<u)(hBank:rawTopActualC4PriorWeighted432 bank u):
    ContDiffAt ℝ 4 (fun A:V=>rawTopActualSignedPriorValue432 N (rawTopActualC4PriorValue432 N bank) cut center A 1) 0:=by
  unfold rawTopActualSignedPriorValue432
  apply ContDiffAt.div_const
  apply ContDiffAt.sum
  intro c _
  let L:=rawTopNativeSignedFinePotentialCLM432 N cut center c
  have hh:ContDiffAt ℝ 4 (fun A:V=>rawTopActualC4PriorValue432 N bank A 1) (L 0):=by
    simpa using rawTopNativeActualC4PriorMultivarFour432 N bank u hu hBank
  exact hh.comp 0 L.contDiff.contDiffAt
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualSignedC3PriorScale432
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualSignedC4PriorScale432
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualSignedC3PriorMultivarFour432
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualSignedC4PriorMultivarFour432
