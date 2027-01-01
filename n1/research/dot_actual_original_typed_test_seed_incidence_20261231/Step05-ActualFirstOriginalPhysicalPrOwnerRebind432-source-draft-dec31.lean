import Step05ActualFirstOriginalPhysicalPrRoster432
import OriginalActualGeneratedComponentIntegrated851
import Mathlib.Tactic

/-! Re-enter the actual original concrete Pr physical roster into
the existing owner geometry/value records. Non-Pr fields copied
literally, including true seeds, selected rows, frozen and tags.
This is a constructor of the original full record BEFORE its graph
is fixed; equality to a preexisting arbitrary Pr owner graph is
not claimed. Need original actual common physical shape/read law. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.Sprint19 XuGap.NativeSchwartz XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualPhysicalRowPriceBinding851
  XuGap.ActualGeneratedComponentIntegrated851
variable (N M:ℕ+)(L:ℕ)
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable {Seed F B C K A H Fr De Tag Pr₀ Z:Type*}
  [Fintype Seed][Fintype F][Fintype B][Fintype C][Fintype K]
  [Fintype A][Fintype H][Fintype De][Fintype Tag][Fintype Pr₀]
  [DecidableEq F][DecidableEq B][DecidableEq C]
variable (regular:Finset (Link (N*2).val))
abbrev Pr:=ActualFirstOriginalPhysicalPr432 N F B regular
variable (G₀:ActualOwnerGeometry (Y:=NativeSite M.val) (Seed:=Seed)
    (F:=F)(B:=B)(C:=C)(K:=K)(A:=A)(H:=H)(Fr:=Fr)(De:=De)(Tag:=Tag)(Pr:=Pr₀))
variable (V₀:ActualOwnerValues (Z:=Z)(F:=F)(B:=B)(C:=C)(K:=K)(A:=A)(H:=H)
    (De:=De)(Tag:=Tag)(Pr:=Pr₀))
variable (X:Input (n:=(N*2).val)(m:=M.val)(F:=F)(B:=B)(C:=C)(K:=K))
variable (cutFine:Paper.Lattice (N*2))(cutMid:Paper.Lattice N)

/-- Same original owner geometry, only original physical profile
labels filled by the concrete five-kind Pr constructor. -/
def actualFirstPhysicalPrOwnerGeometry432:
    ActualOwnerGeometry (Y:=NativeSite M.val)(Seed:=Seed)
      (F:=F)(B:=B)(C:=C)(K:=K)(A:=A)(H:=H)(Fr:=Fr)(De:=De)(Tag:=Tag)
      (Pr:=Pr N regular) where
  sites:=G₀.sites
  r:=G₀.r
  fine:=G₀.fine
  noise:=G₀.noise
  coarse:=G₀.coarse
  compl:=G₀.compl
  affine:=G₀.affine
  w:=G₀.w
  selected:=G₀.selected
  frozen:=G₀.frozen
  fsite:=G₀.fsite
  anchorsDe:=G₀.anchorsDe
  anchorsTag:=G₀.anchorsTag
  anchorsPr:=actualFirstOriginalPrAnchors432 N M L X cutFine cutMid regular
  kindPr:=actualFirstOriginalPrKind432 N regular

/-- This value callback is actualFirstOriginalHeldPrValue432 on
the identical used coordinates when the selected first component
is populated. Keep all original non-Pr numeric rows unchanged. -/
def actualFirstPhysicalPrOwnerValues432
    (profile:Z→Pr N regular→ℂ):
    ActualOwnerValues (Z:=Z)(F:=F)(B:=B)(C:=C)(K:=K)(A:=A)(H:=H)(De:=De)(Tag:=Tag)
      (Pr:=Pr N regular) where
  rows:=V₀.rows
  cur:=V₀.cur
  mean:=V₀.mean
  sg:=V₀.sg
  detLog:=V₀.detLog
  likelihood:=V₀.likelihood
  profile:=profile

theorem actualFirstPhysicalPrOwnerMandatoryValue_eq432
    (profile:Z→Pr N regular→ℂ)(β:ℂ)(z:Z)(p:Pr N regular):
    actualMandatoryValue
      (actualFirstPhysicalPrOwnerGeometry432 N M L regular G₀ X cutFine cutMid)
      (actualFirstPhysicalPrOwnerValues432 N regular V₀ profile)
      β (.inr (.inr (.inr p))) z=profile z p:=rfl

section Held
variable {I R KLabel:Type*}[Fintype I][DecidableEq I][Fintype R]
variable (heldV₀:ActualOwnerValues (Z:=I→ℝ)(F:=F)(B:=B)(C:=C)(K:=K)(A:=A)(H:=H)
    (De:=De)(Tag:=Tag)(Pr:=Pr₀))
variable (w:Windows I (Link (N*2).val×Fin 3))
variable (Aw:Rows (Link (N*2).val×Fin 3) R)(g:ℝ)
variable (heldX:(I→ℝ)→Input (n:=(N*2).val)(m:=M.val)(F:=F)(B:=B)(C:=C)(K:=K))
variable (Sf:Finset F)(Sn:Finset B)
variable (selectedK:Finset KLabel)(originalSupport:KLabel→Finset (NativeSite (N*2).val))
variable (χ:ℝ→ℝ)(δ W:ℝ)
variable (chart haarExtension:Link (N*2).val→(Fin 3→ℝ)→ℝ)

/-- Concrete first Pr numerical owner value, using exact original
held constructor, no arbitrary profile callback. Actual w/Aw/g
must be the component's same selected normalized coordinate
law; actual non-Pr values remain those from heldV₀. -/
def actualFirstPhysicalPrOwnerValuesHeld432:
    ActualOwnerValues (Z:=I→ℝ)(F:=F)(B:=B)(C:=C)(K:=K)(A:=A)(H:=H)(De:=De)(Tag:=Tag)
      (Pr:=Pr N regular):=
  actualFirstPhysicalPrOwnerValues432 N regular heldV₀
    (actualFirstOriginalHeldPrValue432 N M w Aw g heldX regular Sf Sn
      selectedK originalSupport χ δ W chart haarExtension)

end Held

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstPhysicalPrOwnerMandatoryValue_eq432
