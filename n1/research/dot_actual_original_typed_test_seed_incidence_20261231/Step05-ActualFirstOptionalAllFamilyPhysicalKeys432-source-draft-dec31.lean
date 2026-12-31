import Step05ActualFirstTopDetSelectedScalarReentry432
import Step05ActualFirstRegularEnergySelectedScalarReentry432
import Step05ActualFirstSignedEllOptionalScalarReentry432
import Step05ActualFirstOriginalPhysicalPrRoster432
import Step05ActualFirstOptionalSelectedKeyReentry432
import Step05ActualPrimaryRemoteEAndShortTaylorOptionalVariants432
import Mathlib.Tactic

/-! Original first startup optional scalar finite truncation key
families, by literal physical typed source. One Pr bucket dispatches
raw F/B defaults, q, chart and Haar (no duplicate). Ratio, B, K,
numbered old E, Graph and Log stay their existing separate roles.
Primary E expansion variant only when the actual chronology uses
it; occupied numbered E has primaryE roster empty. Actual finite
source rosters and complete selected variant/read registration
are still named. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
variable (N M:ℕ+)
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
variable {H F B C K E:Type*}
variable (regular:Finset (XuGap.ActualFiniteSU2OverlapU01.Link (N*2).val))

/-- Original physical family constructors before any scalar selection.
Short Taylor grades are not keys. Rare representatives are variants
of the same selected h, not additional scalar key occurrences. -/
abbrev ActualFirstOptionalPhysicalKey432:Type* :=
  ActualFirstTopDetScalarKey432 N ⊕
    (ActualFirstRegularEnergyKey432 H F B C K ⊕
      (ActualFirstEllOptionalScalarKey432 N M ⊕
        (ActualFirstOriginalPhysicalPr432 N F B regular ⊕ E)))

/-- Literal finite truncation of each ORIGINAL physical key list,
not a new numerical nonzero detector or geometry-dependent omission. -/
def actualFirstOptionalPhysicalRoster432
    (topDet:Finset (ActualFirstTopDetScalarKey432 N))
    (energy:Finset (ActualFirstRegularEnergyKey432 H F B C K))
    (ell:Finset (ActualFirstEllOptionalScalarKey432 N M))
    (pr:Finset (ActualFirstOriginalPhysicalPr432 N F B regular))
    (primaryE:Finset E):
    Finset (ActualFirstOptionalPhysicalKey432 N M (H:=H)(F:=F)(B:=B)(C:=C)(K:=K)(E:=E) regular):=
  topDet.disjSum (energy.disjSum (ell.disjSum (pr.disjSum primaryE)))

/-- All other sources have one original scalar label. E may use
raw/pr/comp exclusive alternatives. Actual rare variants, when
applicable, further refine this same label, not its physical key.
Validity of per-key remoteness/eligibility is via actual value zero. -/
def actualFirstOptionalBaseVariant432
    (key:ActualFirstOptionalPhysicalKey432 N M (H:=H)(F:=F)(B:=B)(C:=C)(K:=K)(E:=E) regular):
    Type :=
  match key with
  | .inr (.inr (.inr (.inr _)))=>ActualPrimaryEVariant432
  | _=>Unit

instance actualFirstOptionalBaseVariantFinite432
    (k:ActualFirstOptionalPhysicalKey432 N M (H:=H)(F:=F)(B:=B)(C:=C)(K:=K)(E:=E) regular):
    Fintype (actualFirstOptionalBaseVariant432 N M regular k):=by
  rcases k with a|(b|(c|(d|e))) <;>
    simp only [actualFirstOptionalBaseVariant432] <;> infer_instance

/-- Actual finite truncation subtype: every bank list's original
physical key is retained even if its numerical factor vanishes. -/
abbrev ActualFirstOptionalTruncatedKey432
    (roster:Finset (ActualFirstOptionalPhysicalKey432 N M
      (H:=H)(F:=F)(B:=B)(C:=C)(K:=K)(E:=E) regular)) :=
  {k//k∈roster}

variable {Z:Type*}
variable (topValue:Z→ActualFirstTopDetScalarKey432 N→ℂ)
variable (energyValue:Z→ActualFirstRegularEnergyKey432 H F B C K→ℂ)
variable (ellValue:Z→ActualFirstEllOptionalScalarKey432 N M→ℂ)
variable (prValue:Z→ActualFirstOriginalPhysicalPr432 N F B regular→ℂ)
variable (eValue:Z→E→ActualPrimaryEVariant432→ℂ)

/-- Each function above must be its named actual numerical subbank
already produced: top/determinant, grouped energy+affine/mean,
signed ell, same Pr, and original primary E raw/pr/comp. This is
one exact dispatch, not proof those sources were populated. -/
def actualFirstOptionalPhysicalValue432 (z:Z):
    (k:ActualFirstOptionalPhysicalKey432 N M (H:=H)(F:=F)(B:=B)(C:=C)(K:=K)(E:=E) regular)→
      actualFirstOptionalBaseVariant432 N M regular k→ℂ
  | .inl k,_=>topValue z k
  | .inr (.inl k),_=>energyValue z k
  | .inr (.inr (.inl k)),_=>ellValue z k
  | .inr (.inr (.inr (.inl k))),_=>prValue z k
  | .inr (.inr (.inr (.inr k))),v=>eValue z k v

/-- Exact original finite truncated key callback, suitable for the
existing selected variant image and one actual selected S key. -/
def actualFirstOptionalTruncatedValue432
    (roster:Finset (ActualFirstOptionalPhysicalKey432 N M
      (H:=H)(F:=F)(B:=B)(C:=C)(K:=K)(E:=E) regular))
    (k:ActualFirstOptionalTruncatedKey432 N M regular roster)
    (v:actualFirstOptionalBaseVariant432 N M regular k.1)(z:Z):ℂ:=
  actualFirstOptionalPhysicalValue432 N M regular
    topValue energyValue ellValue prValue eValue z k.1 v

/-- Actual occupied numbered E branch: no separate primary E
optional key is introduced. The existing Old numbered role retains
its own E scalar and incidence factorial. -/
theorem actualFirstOptionalPhysicalRoster_noPrimaryE432
    (topDet:Finset (ActualFirstTopDetScalarKey432 N))
    (energy:Finset (ActualFirstRegularEnergyKey432 H F B C K))
    (ell:Finset (ActualFirstEllOptionalScalarKey432 N M))
    (pr:Finset (ActualFirstOriginalPhysicalPr432 N F B regular))
    (e:E):
    (Sum.inr (Sum.inr (Sum.inr (Sum.inr e))))∉
      actualFirstOptionalPhysicalRoster432 N M regular topDet energy ell pr (∅:Finset E):=by
  classical
  simp [actualFirstOptionalPhysicalRoster432]

end Step17Source.Occupied.Marked
