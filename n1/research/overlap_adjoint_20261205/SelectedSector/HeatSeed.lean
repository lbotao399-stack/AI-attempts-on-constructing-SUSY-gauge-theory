import SelectedSector.Heat
import SelectedSector.BasisRead
import XuGap.OriginalRNPhysicalBasisPoincareMetadataAE851
import XuGap.ActualCommonRNPhysicalGradeVacuum

/-! The full operator and vector rosters depend only on the common
heat source, the averaging sequence and a countable alphabet. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1200000

open NativeSchwartz
variable {H W L I J Λ : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [AddCommGroup W] [Module ℂ W] [Group L] [TopologicalSpace L]
    [Encodable I] [Encodable J] [MeasurableSpace Λ]
    {S : JointSpectrum H} {F : ContinuumFields S.resolution (Bool × W)}
    {C : Common S F Λ}
variable (D : Heat F L I J) (A : ℕ → H →L[ℂ] H) (X : ℕ → ActualGroundAtom F)

abbrev Heat.positions := fun (i : I) (x : Momentum) => D.P.P (D.g i) x

abbrev Heat.seed := originalRNGroupSeed851 D.charges D.P.W D.g A

abbrev Heat.primitive :=
  originalRNPhysicalHeatSeed851 (I:=I) (ι:=J) D.positions (D.seed A) (D.M ∘ D.b)

abbrev Heat.full := actualCompleteSpectralSeed S (D.primitive A)

abbrev Heat.vectors := actualOriginalSpectralVectorRoster (S:=S) (wordBase X) (D.primitive A)

theorem Heat.vacuum : D.vectors A X 0 = F.vacuum :=
  (originalRNPhysicalRosterAnchor851 D.positions (D.M ∘ D.b) (wordBase X) (D.seed A)).trans
    (wordBase_zero X)

theorem Heat.word (w : List ℕ) :
    D.vectors A X (wordIndex w) = value F (w.map X) := wordBase_read X (D.full A) w

omit [Encodable J] in
theorem Heat.grade :
    D.seed A (originalRNPhysicalAllOldIndex851 I 0) = F.grade.sign :=
  originalRNPhysicalAllOldRead851 F (D.generators 0) D.P D.g (fun _ => F.grade.sign) A 0

theorem Heat.member (e : Bool) (i : Fin 2) (j : ℕ) :
    originalRNPhysicalChargeCol851 S F.susy (D.generators 0).cutoff e i j ∈ closure (range (D.full A)) :=
  originalRNPhysicalAllChargeMem851 F (D.generators 0) D.M D.b D.P D.g
    (fun _ => F.grade.sign) A e i j

omit [Encodable J] in
theorem Heat.comm (C : Common S F Λ) (T : ActualOperators8Labels F)
    (hA : ∀ n U, MeasurableSet U → Commute (C.p U) (A n)) (n : ℕ)
    (U : Set Λ) (hU : MeasurableSet U) : Commute (C.p U) (D.seed A n) :=
  originalRNGroupSeed_center851 D.charges D.P.W D.g A (C.p U)
    (fun k => D.charges_comm C T k U hU) (fun k => hA k U hU) (fun l => D.central C l U hU) n

variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    (v : ℕ → Y)

abbrev Heat.Closure :=
  ActualRNClosureSpectrum S (D.full A) v actualRNPrimitiveRoster_step
    (actualCompleteSpectralReal_mem S (D.primitive A))

structure DrawFacts (D : Heat F L I J) (A : ℕ → H →L[ℂ] H) (X : ℕ → ActualGroundAtom F)
    (v : ℕ → Y) (K : D.Closure A v) (U : Raw K.spectrum W L) : Prop where
  links : Links K U D.M (D.generators 0)
  position : U.A.P = D.P.P
  momentum : U.A.G = D.P.G
  labels : U.a = D.a
  center : U.z = D.z
  vacuum : v 0 = U.fields.vacuum
  words : ∀ w : List ℕ, v (wordIndex w) = value U.fields (w.map X)
  cuts : ∀ n, OriginalRNReadEq851 (D.full A) K.R
    (S.read (originalRNPhysicalCutFamily851 D.positions n))
    (K.spectrum.read (originalRNPhysicalCutFamily851 D.positions n))
  group : ∀ i, OriginalRNReadEq851 (D.full A) K.R (D.P.W (D.g i) : H →L[ℂ] H)
    (U.A.W (D.g i) : Y →L[ℂ] Y)
  rank : ∀ y, K.spectrum.cut 0 y = ⟪v 0,y⟫_ℂ • v 0

def Draw (D : Heat F L I J) (A : ℕ → H →L[ℂ] H) (X : ℕ → ActualGroundAtom F)
    (v : ℕ → Y) :=
  Σ K : D.Closure A v, {U : Raw K.spectrum W L // DrawFacts D A X v K U}

#print axioms XuGap.SelectedSector.DrawFacts
#print axioms XuGap.SelectedSector.Heat.positions
#print axioms XuGap.SelectedSector.Heat.seed
#print axioms XuGap.SelectedSector.Heat.primitive
#print axioms XuGap.SelectedSector.Heat.full
#print axioms XuGap.SelectedSector.Heat.vectors
#print axioms XuGap.SelectedSector.Heat.vacuum
#print axioms XuGap.SelectedSector.Heat.word
#print axioms XuGap.SelectedSector.Heat.grade
#print axioms XuGap.SelectedSector.Heat.member
#print axioms XuGap.SelectedSector.Heat.comm
#print axioms XuGap.SelectedSector.Heat.Closure
#print axioms XuGap.SelectedSector.Draw
end XuGap.SelectedSector
