import SelectedSector.Raw
import SelectedSector.Tags
import XuGap.OriginalU06RNClosureWard851
import XuGap.ActualCommonRNOriginalWardNorm
import XuGap.ActualCommonRNWardGraph
import XuGap.OriginalRNPhysicalChargeRegister851
import XuGap.OriginalU06RNFullSupport851
import XuGap.ActualCommonRNSpectralClosureData

/-! Read every bounded input band of the actual fields and charges.
Only the common representation has to satisfy the local identities. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1200000

open NativeSchwartz
open scoped CompactlySupported
variable {H K W L : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [AddCommGroup W] [Module ℂ W] [Group L] [TopologicalSpace L]
    {S : JointSpectrum H} {F : ContinuumFields S.resolution (Bool × W)}
    {M : Bool × W → OriginalU06HeatFamily851 S}
    {B : ℕ → H →L[ℂ] H} {v : ℕ → K} {r : ℕ → ℕ → ℕ}
    {hMem : ∀ f : C_c(FourMomentum,ℝ), S.read (actualCompactRealSymbol f) ∈ closure (range B)}
    {C : ActualRNClosureSpectrum S B v r hMem} {U : Raw C.spectrum W L}
    {hGen : IsTranslationGenerator S 0 (F.susy.P 0)}

structure Links (C : ActualRNClosureSpectrum S B v r hMem)
    (U : Raw C.spectrum W L) (M : Bool × W → OriginalU06HeatFamily851 S)
    (hGen : IsTranslationGenerator S 0 (F.susy.P 0)) : Prop where
  original : ∀ i f, (F.smear i f).act = originalU06ActualSmear851 (M i) f
  parity : U.fields.parity = F.parity
  star : U.fields.conjugate = F.conjugate
  band : ∀ j, OriginalRNReadEq851 B C.R (S.resolution.band j) (C.spectrum.resolution.band j)
  read : ∀ i f j, OriginalRNReadEq851 B C.R ((originalU06RNFullRegister851 (M i) f).cols j)
    ((U.F.forward i f).cols j)
  charge : ∀ (e : Bool) i j, OriginalRNReadEq851 B C.R
    (originalRNPhysicalChargeCol851 S F.susy hGen.cutoff e i j)
    (((if e then U.B else U.Q) i).col j)

variable (h : Links C U M hGen)

include h in
theorem Links.ward (e : Bool) (i : Fin 2) (a d : Bool × W) (f : SpaceTest)
    (hw : gradedDiff (originalRNPhysicalChargeAct851 S F.susy e i) (F.smear a f).act
      (F.parity a) = (F.smear d f).act) :
    gradedDiff (((if e then U.B else U.Q) i).act) (U.F.forward a f).act
      (F.parity a) = (U.F.forward d f).act := by
  let P := originalRNPhysicalChargeRegister851 S F.susy hGen.cutoff e i
  let A := originalU06RNFullRegister851 (M a) f
  let D := originalU06RNFullRegister851 (M d) f
  have he : gradedDiff P.act A.act (F.parity a) = D.act := by
    unfold P A D
    rw [originalRNPhysicalChargeRegister_act851,originalU06RNFullRegister_act851,
      originalU06RNFullRegister_act851,← h.original,← h.original]
    exact hw
  apply actualRNWardGraph_fromBands
  intro j
  apply actualRNNormWardBand
  exact originalRNClosureWardLimit851 B C.R C.mulClosed C.mulLaw C.addClosed C.smulClosed
    C.addLaw C.smulLaw C.cost P ((if e then U.B else U.Q) i) A D (U.F.forward a f)
    (U.F.forward d f) h.band (h.charge e i) (h.read a f) (h.read d f) (F.parity a) j
    (actualRNOriginalWardNorm_ofExact P A D (originalU06RNFullSupport851 (M a) f)
      (originalU06RNFullSupport851 (M d) f)
      (originalRNPhysicalChargeCol_right851 S F.susy hGen.cutoff e i) (F.parity a) he j)

def Links.operators (T : ActualOperators8Labels F) : ActualOperators8Labels U.fields where
  qLabel := T.qLabel
  barLabel := T.barLabel
  qParity i a := by rw [h.parity]; exact T.qParity i a
  barParity i a := by rw [h.parity]; exact T.barParity i a
  qIdentity i a f hf := by
    rw [h.parity]
    exact h.ward false i a (T.qLabel i a) f (T.qIdentity i a f hf)
  barIdentity i a f hf := by
    rw [h.parity]
    exact h.ward true i a (T.barLabel i a) f (T.barIdentity i a f hf)

#print axioms XuGap.SelectedSector.Links
#print axioms XuGap.SelectedSector.Links.ward
#print axioms XuGap.SelectedSector.Links.operators
end XuGap.SelectedSector
