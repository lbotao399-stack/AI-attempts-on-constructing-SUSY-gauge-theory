import ActualHardTwoMarks
import ActualOwnerOrdinaryChildFiber432
import ActualOwnerOriginalHeldHaar432
import OriginalActualPhysicalRowPriceBinding851
import OriginalActualGeneratedComponentIntegrated851

/-! Literal first compound raw field and seed-site producer. Fine gauge
vertex projection traverses the hard-two tree before the ordinary
centered parent, while the fermion child tree remains on MID. The
source-chart M,N,ell and actual selected label/anchor rosters remain
the analytic occupied component's generated values. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Reindex
open XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualChosenSeedSector851
open XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualGeneratedComponentIntegrated851
open scoped BigOperators
variable (N M : ℕ+) (L : ℕ)

/-- Actual hard-two cell rooted at 2x+1, with the cyclic predecessor
convention at fine site zero. These are exactly the relative-tree
cells with parity offsets 0,1. -/
def hardMidParent (x : Paper.Lattice (N*2)) : Paper.Lattice N :=
  fun μ => (((x μ).val + 2*N.val-1)/2 : ℕ)

theorem hardMidParent_fineSite (x : Paper.Lattice N) :
    hardMidParent N (Paper.fineSite x) = x := by
  funext μ
  unfold hardMidParent
  rw [fineSite_val]
  have h : (2*(x μ).val+1+2*N.val-1)/2 = (x μ).val+N.val := by omega
  rw [h,Nat.cast_add,ZMod.natCast_self,add_zero,ZMod.natCast_zmod_val]

/-- Native ordinary parent after the *actual* hard-two tree projection,
on the source coordinate chart of the final ordinary owner. -/
def compoundNativeParent (cutN : Paper.Lattice N) (x : Paper.Lattice (N*2)) :
    NativeSite M.val :=
  nativeCenteredParent (m:=M.val) L ((siteEquiv N cutN).symm (hardMidParent N x))

theorem compound_parent_at_mid (cutN : Paper.Lattice N) (x : Paper.Lattice N) :
    compoundNativeParent N M L cutN (Paper.fineSite x) =
      nativeCenteredParent (m:=M.val) L ((siteEquiv N cutN).symm x) := by
  simp [compoundNativeParent,hardMidParent_fineSite]

abbrev Face (K : ℕ+) := Paper.Lattice K × Fin 4 × Fin 4

/-- Each true plaquette incident vertex is projected through the actual
first hard-two tree, preserving ALL fine flagged faces including ones
not among the designated four-tile coarse plaquettes. -/
def firstFineIncident (cutN : Paper.Lattice N) (p : Face (N*2)) :
    Finset (NativeSite M.val) :=
  let (x,μ,ν) := p
  {compoundNativeParent N M L cutN x,
   compoundNativeParent N M L cutN (x+Paper.unitStep μ),
   compoundNativeParent N M L cutN (x+Paper.unitStep ν),
   compoundNativeParent N M L cutN (x+Paper.unitStep μ+Paper.unitStep ν)}

def firstFineAnchor (cutN : Paper.Lattice N) (p : Face (N*2)) :
    NativeSite M.val := compoundNativeParent N M L cutN p.1

theorem firstFineAnchor_mem (cutN : Paper.Lattice N) (p : Face (N*2)) :
    firstFineAnchor N M L cutN p ∈ firstFineIncident N M L cutN p := by
  obtain ⟨x,μ,ν⟩ := p
  simp [firstFineAnchor,firstFineIncident]

variable {F B C K : Type} [Fintype F] [Fintype B] [Fintype C] [Fintype K]
  [DecidableEq F] [DecidableEq C]

/-- Take the exact generated first chart's non-field numerical rows,
but read actual fine and output links from the same hard-two Haar
variables. The soft output field is W; MID V is not mistakenly
identified with W. Noise predictor comes from actual soft kernel
read at the given held draw. -/
def firstPhysicalInput
    (cutFine : Paper.Lattice (N*2)) (cutOut : Paper.Lattice M)
    (R : RField N) (V : Paper.GaugeField N) (W : Paper.GaugeField M)
    (qHeld : B → Paper.SU2)
    (chart : Input (n:=(N*2).val) (m:=M.val) (F:=F) (B:=B) (C:=C) (K:=K)) :
    Input (n:=(N*2).val) (m:=M.val) (F:=F) (B:=B) (C:=C) (K:=K) :=
  { chart with
    U := sourceConfig (N*2) cutFine (restore N R V)
    V := sourceConfig M cutOut W
    Q := fun b=>sourceLink (qHeld b) }

theorem firstInput_fine (cutFine : Paper.Lattice (N*2)) (cutOut : Paper.Lattice M)
    (R : RField N) (V : Paper.GaugeField N) (W : Paper.GaugeField M)
    (qHeld : B → Paper.SU2)
    (chart : Input (n:=(N*2).val) (m:=M.val) (F:=F) (B:=B) (C:=C) (K:=K))
    (x : XuGap.ActualFiniteSU2OverlapU01.Site (N*2).val) (μ : Fin 4) :
    (firstPhysicalInput N M cutFine cutOut R V W qHeld chart).U (x,μ) =
      sourceLink (restore N R V (siteEquiv (N*2) cutFine x,μ)) := rfl

/-- Exact V.rows field for the existing ActualOwnerValues receiver:
computed from the actual native six physical rows, not an
independently supplied energy matrix. -/
def firstOwnerRows {Z H : Type}
    (cutFine : Paper.Lattice (N*2)) (cutOut : Paper.Lattice M)
    (R : Z → RField N) (V : Z → Paper.GaugeField N)
    (W : Z → Paper.GaugeField M) (qHeld : Z → H → B → Paper.SU2)
    (chart : Z → H → Input (n:=(N*2).val) (m:=M.val) (F:=F) (B:=B) (C:=C) (K:=K))
    (z : Z) (h : H) : XuGap.ActualSixPhysicalRows851.Rows F B C K :=
  (firstPhysicalInput N M cutFine cutOut (R z) (V z) (W z)
    (qHeld z h) (chart z h)).eval

#print axioms hardMidParent_fineSite
#print axioms compound_parent_at_mid
#print axioms firstFineAnchor_mem
#print axioms firstInput_fine
end Step17Source.Occupied.HardTwo

namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Reindex
open XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualChosenSeedSector851
open XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualGeneratedComponentIntegrated851
open scoped BigOperators
variable (N M : ℕ+) (L : ℕ)
local instance : PseudoMetricSpace (NativeSite M.val) := nativeCoarseMetric M.val
variable {F B C K Flag A H Fr De Tag Pr : Type}
  [Fintype F] [Fintype B] [Fintype C] [Fintype K] [DecidableEq F] [DecidableEq C]
  [DecidableEq B] [DecidableEq Flag]
  [Fintype A] [Fintype H] [Fintype De] [Fintype Tag] [Fintype Pr]
  [Fintype Flag]

variable (cutFine : Paper.Lattice (N*2)) (cutN : Paper.Lattice N)
variable (X : H → Input (n:=(N*2).val) (m:=M.val) (F:=F) (B:=B) (C:=C) (K:=K))

def componentFineFace (h : H) (p : F) : Face (N*2) :=
  (siteEquiv (N*2) cutFine ((X h).fx p),(X h).fμ p,(X h).fν p)

/-- Actual first seed incidence: use the physical first compound
parent for fine flagged face, actual original output bond incidence
for noise, actual assigned flag root for each selected failed cell. -/
def firstGeneratedSeedSites (h0 : H)
    (flag : Flag → NativeSite M.val) (Sf : Finset F) (Sn : Finset B) (Bad : Finset Flag)
    (s : actualChosenSeeds Sf Sn Bad) : Finset (NativeSite M.val) :=
  Sum.elim
    (fun p => firstFineIncident N M L cutN (componentFineFace N M cutFine X h0 p))
    (Sum.elim (physicalNoiseIncident (X h0)) (fun f=>{flag f})) s.val

/-- Native G now has the literal first seed-site and physical three
primary anchor maps. Remaining anchors belong to the generated
complement/affine/determinant/tag/profile query rosters; those are
passed exactly, not deduced from raw Haar. -/
def firstGeneratedOwnerGeometry (h0 : H)
    (flag : Flag → NativeSite M.val) (Sf : Finset F) (Sn : Finset B) (Bad : Finset Flag)
    (r : ℝ) (compl : H → K → NativeSite M.val)
    (affine : H → A → NativeSite M.val) (w : H → ℝ) (selected : H → A → Bool)
    (frozen : Finset Fr) (fsite : Fr → NativeSite M.val)
    (anchorsDe : De → Finset (NativeSite M.val)) (anchorsTag : Tag → Finset (NativeSite M.val))
    (anchorsPr : Pr → Finset (NativeSite M.val))
    (kindPr : Pr → XuGap.NativeSchwartz.OriginalShortMandatoryKind851) :
    ActualOwnerGeometry (Y:=NativeSite M.val) (Seed:=actualChosenSeeds Sf Sn Bad)
      (F:=F) (B:=B) (C:=C) (K:=K) (A:=A) (H:=H) (Fr:=Fr)
      (De:=De) (Tag:=Tag) (Pr:=Pr) where
  sites := firstGeneratedSeedSites N M L cutFine cutN X h0 flag Sf Sn Bad
  r := r
  fine h p := firstFineAnchor N M L cutN (componentFineFace N M cutFine X h p)
  noise h b := toNativeSite ((X h).bond b).1
  coarse h q := toNativeSite ((X h).cx q)
  compl := compl
  affine := affine
  w := w
  selected := selected
  frozen := frozen
  fsite := fsite
  anchorsDe := anchorsDe
  anchorsTag := anchorsTag
  anchorsPr := anchorsPr
  kindPr := kindPr

/-- Actual V producer: only the raw six physical rows are replaced
by their exact literal reindex. Every other value is the original
actual generated component's same-history query, never an invented
normalizer or independent mean. -/
def firstGeneratedOwnerValues {Z : Type}
    (cutOut : Paper.Lattice M)
    (R : Z → RField N) (V : Z → Paper.GaugeField N) (W : Z → Paper.GaugeField M)
    (qHeld : Z → H → B → Paper.SU2)
    (chart : Z → H → Input (n:=(N*2).val) (m:=M.val) (F:=F) (B:=B) (C:=C) (K:=K))
    (actualQueries : ActualOwnerValues (Z:=Z) (F:=F) (B:=B) (C:=C) (K:=K)
      (A:=A) (H:=H) (De:=De) (Tag:=Tag) (Pr:=Pr)) :
    ActualOwnerValues (Z:=Z) (F:=F) (B:=B) (C:=C) (K:=K)
      (A:=A) (H:=H) (De:=De) (Tag:=Tag) (Pr:=Pr) :=
  {actualQueries with
    rows := firstOwnerRows N M cutFine cutOut R V W qHeld chart}

end Step17Source.Occupied.HardTwo

namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Reindex
open XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualGeneratedSeedGeometry851
variable (N M : ℕ+) (L : ℕ)
variable {F B C K : Type} [Fintype F] [Fintype B] [Fintype C] [Fintype K]
  [DecidableEq F] [DecidableEq C]

/-- All subsequent ordinary physical source inputs have direct
actual same-grid fine and output fields, with the same native
sourceConfig reindex. No duplicate hard-two projection or new
noise factor enters their row values. -/
def ordinaryPhysicalInput
    (cutN : Paper.Lattice N) (cutM : Paper.Lattice M)
    (V : Paper.GaugeField N) (W : Paper.GaugeField M)
    (qHeld : B → Paper.SU2)
    (chart : Input (n:=N.val) (m:=M.val) (F:=F) (B:=B) (C:=C) (K:=K)) :
    Input (n:=N.val) (m:=M.val) (F:=F) (B:=B) (C:=C) (K:=K) :=
  { chart with U := sourceConfig N cutN V
               V := sourceConfig M cutM W
               Q := fun b=>sourceLink (qHeld b) }

theorem ordinaryInput_read
    (cutN : Paper.Lattice N) (cutM : Paper.Lattice M)
    (V : Paper.GaugeField N) (W : Paper.GaugeField M)
    (qHeld : B → Paper.SU2)
    (chart : Input (n:=N.val) (m:=M.val) (F:=F) (B:=B) (C:=C) (K:=K))
    (x : XuGap.ActualFiniteSU2OverlapU01.Site N.val) (μ : Fin 4) :
    (ordinaryPhysicalInput N M cutN cutM V W qHeld chart).U (x,μ) =
      sourceLink (V (siteEquiv N cutN x,μ)) := rfl

/-- Correct ordinary anchor map and compound first anchor agree at
an actual MID root, independently of cut coordinate shift. -/
theorem ordinaryAnchor_after_hardTwo
    (cutN : Paper.Lattice N) (x : Paper.Lattice N) :
    compoundNativeParent N M L cutN (Paper.fineSite x) =
      nativeCenteredParent (m:=M.val) L ((siteEquiv N cutN).symm x) :=
  compound_parent_at_mid N M L cutN x

end Step17Source.Occupied.HardTwo
