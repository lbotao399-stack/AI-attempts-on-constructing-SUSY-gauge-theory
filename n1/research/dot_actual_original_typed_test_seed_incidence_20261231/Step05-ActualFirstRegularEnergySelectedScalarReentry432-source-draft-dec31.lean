import Step05ActualFirstOptionalExponentMayerDelta432
import ActualFirstGroupedEnergyRowBirth432
import OriginalActualGeneratedComponentIntegrated851
import Mathlib.Tactic

/-! Actual first short optional scalar ROW subset. The raw physical
parent and its selected negative affine squares form one grouped
exponent; positive mean square remains its original separate key.
The mandatory H200 location uses the same original typed seed
incidence and actual physical anchor. This evaluates only the
genuine protected regular plateau (hard/outer factors all one).
Required B rows remain in the original mandatory ledger. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.NativeSchwartz XuGap.ActualGeneratedOwnerData851
  XuGap.ActualGeneratedComponentIntegrated851 XuGap.ActualEnergyOccurrence851
  XuGap.ActualSixPhysicalRows851
open scoped BigOperators

abbrev ActualFirstRegularEnergyKey432 (H F B C K:Type*) :=
  H × (RawRow F B C K ⊕ InputRow F B)

variable {Y Seed F B C K H Fr De Tag Pr Z:Type*}
  [PseudoMetricSpace Y][Fintype Y][Fintype Seed][Fintype F][Fintype B]
  [Fintype C][Fintype K][Fintype H][Fintype De][Fintype Tag][Fintype Pr][DecidableEq C]

variable (G:ActualOwnerGeometry (Y:=Y) (Seed:=Seed) (F:=F) (B:=B) (C:=C)
  (K:=K) (A:=InputRow F B) (H:=H) (Fr:=Fr) (De:=De) (Tag:=Tag) (Pr:=Pr))
variable (V:ActualOwnerValues (Z:=Z) (F:=F) (B:=B) (C:=C)
  (K:=K) (A:=InputRow F B) (H:=H) (De:=De) (Tag:=Tag) (Pr:=Pr))

def actualFirstRegularEnergyAnchor432 (key:ActualFirstRegularEnergyKey432 H F B C K):Y:=
  match key.2 with
  | .inl p=>rawAnchor (G.fine key.1) (G.noise key.1) (G.coarse key.1) (G.compl key.1) p
  | .inr p=>G.affine key.1 p

def actualFirstRegularEnergyKind432 (key:ActualFirstRegularEnergyKey432 H F B C K):
    OriginalShortMandatoryKind851:=
  match key.2 with
  | .inl _=>.residualAction
  | .inr _=>.affineRow

/-- Literal original H200 mandatory query at this same grouped
raw parent or actual positive mean row. Same seed incidence,
not an arbitrary changed region nor untyped threshold superset. -/
def actualFirstRegularEnergyRequired432 (key:ActualFirstRegularEnergyKey432 H F B C K):Prop:=
  ∃s:Seed,originalFullMandatoryNear851 G.sites G.r actualFirstRegularEnergyKind432
    (fun l=>{actualFirstRegularEnergyAnchor432 G l}) key s


/-- Exact grouped parent location equals its actual affine location:
all matching negative current squares share the original H200
radius. The parent-anchor registration is the true physical first
row geometry, not inferred from numerical values. -/
theorem actualFirstRegularEnergyParentRequired_eq432
    (h:H)(a:InputRow F B)
    (hParent:G.affine h a=
      rawAnchor (G.fine h) (G.noise h) (G.coarse h) (G.compl h)
        (actualFirstAffineParent432 (C:=C) (K:=K) a)):
    actualFirstRegularEnergyRequired432 G (h,.inr a)=
      actualFirstRegularEnergyRequired432 G (h,.inl (actualFirstAffineParent432 (C:=C) (K:=K) a)):=by
  unfold actualFirstRegularEnergyRequired432 originalFullMandatoryNear851
  simp [actualFirstRegularEnergyAnchor432,actualFirstRegularEnergyKind432,
    OriginalShortMandatoryKind851.radius,hParent]

variable (sf:H→F→Bool)(sb:H→B→Bool)

def actualFirstRegularEnergyValue432 (z:Z)(key:ActualFirstRegularEnergyKey432 H F B C K):ℝ:=
  match key.2 with
  | .inl p=>actualFirstPairedRawEnergy432 (V.rows z) G.w sf sb (V.cur z) (V.mean z) key.1 p
  | .inr p=>actualFirstPositiveMeanEnergy432 (V.rows z) G.w sf sb (V.cur z) (V.mean z) key.1 p

/-- The same actual row affine mask is already selected in G.
This exact identity is the original entire raw/current/mean sum
before optional/mandatory split; it does not add a channel weight. -/
theorem actualFirstRegularEnergyValue_sum432 (z:Z)
    (hSelected:G.selected=actualFirstWholeParentSelected432 sf sb):
    (∑key:ActualFirstRegularEnergyKey432 H F B C K,
      actualFirstRegularEnergyValue432 G V sf sb z key)=
    ∑l:EnergyRow H F B C K (InputRow F B),
      energyValue (V.rows z) G.w G.selected (V.cur z) (V.mean z) l:=by
  rw [hSelected]
  have h:=actualFirstPairedRawEnergy_all432 (V.rows z) G.w sf sb (V.cur z) (V.mean z)
  simpa [ActualFirstRegularEnergyKey432,actualFirstRegularEnergyValue432,
    Fintype.sum_prod_type,Fintype.sum_sum_type,Finset.sum_add_distrib] using h

/-- Exact actual regular optional row negative-log exponent; actual
eligible branch is fixed and complete hard/outer plateau is assumed.
A required row's OPTIONAL slot is zero, not its physical required value. -/
def actualFirstRegularEnergyMayer432 (β:ℂ)
    (eligible:ActualFirstRegularEnergyKey432 H F B C K→Prop)
    (z:Z)(key:ActualFirstRegularEnergyKey432 H F B C K):ℂ:=by
  classical
  exact if eligible key ∧ ¬actualFirstRegularEnergyRequired432 G key then
    actualFirstOptionalExponentMayer432 (β*(actualFirstRegularEnergyValue432 G V sf sb z key:ℂ))
    else 0

theorem actualFirstRegularEnergyMayerDelta432 (β:ℂ)
    (eligible:ActualFirstRegularEnergyKey432 H F B C K→Prop)
    (z w:Z)(key:ActualFirstRegularEnergyKey432 H F B C K)
    (hGood:eligible key)(hOpt:¬actualFirstRegularEnergyRequired432 G key)
    (d p:ℝ)
    (hd:‖β*(actualFirstRegularEnergyValue432 G V sf sb z key:ℂ)-
          β*(actualFirstRegularEnergyValue432 G V sf sb w key:ℂ)‖≤d)
    (hp:‖β*(actualFirstRegularEnergyValue432 G V sf sb w key:ℂ)‖≤p):
    ‖actualFirstRegularEnergyMayer432 G V sf sb β eligible z key-
      actualFirstRegularEnergyMayer432 G V sf sb β eligible w key‖≤d*Real.exp (p+d):=by
  classical
  simp only [actualFirstRegularEnergyMayer432,hGood,hOpt,and_self,if_true]
  exact actualFirstOptionalExponentMayerDeltaCommonBound432 _ _ d p hd hp

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstRegularEnergyValue_sum432
#print axioms Step17Source.Occupied.Marked.actualFirstRegularEnergyMayerDelta432
