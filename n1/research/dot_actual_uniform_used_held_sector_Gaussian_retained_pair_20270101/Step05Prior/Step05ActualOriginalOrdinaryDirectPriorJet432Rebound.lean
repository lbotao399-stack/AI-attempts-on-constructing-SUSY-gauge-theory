import Step05ActualOriginalOrdinaryDirectFineClassicalJet432Rebound

/-! Direct original canonical previous curvature bank, on the
same genuine actual original source as the numerical P3/P4.
All lifted relative placements, positive face axes, color
tensor coefficients, and numbered root/channel occurrences
remain literal. Use the actual unaveraged universal arrays
and average the WHOLE transformed gauge scalar once;
if already transformed/H-averaged record bank is used, use
the corresponding channel evaluator instead, not both. -/
noncomputable section
set_option autoImplicit false
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators Matrix
variable (N:ℕ+)
local instance : NeZero N.val:=⟨N.ne_zero⟩

abbrev RawTopDirectC3Bank432:=
  (Fin 2→LiftVector)→(Fin 3→HistTwo)→(Fin 3→Fin 3)→ℝ
abbrev RawTopDirectC4Bank432:=
  (Fin 3→LiftVector)→(Fin 4→HistTwo)→(Fin 4→Fin 3)→ℝ

def rawTopDirectC3Route432(z:Fin 2→LiftVector)(i:Fin 3):List Step:=
  if hi:i.val<2 then canonicalRoute (z ⟨i.val,hi⟩) else []

def rawTopDirectC4Route432(z:Fin 3→LiftVector)(i:Fin 4):List Step:=
  if hi:i.val<3 then canonicalRoute (z ⟨i.val,hi⟩) else []

def rawTopDirectC3Leaf432(A:RawTopPhysicalPotential432 N.val)
    (x:Site N.val)(z:Fin 2→LiftVector)(f:Fin 3→HistTwo)(c:Fin 3→Fin 3)
    (i:Fin 3)(k:ℕ):ℝ:=
  rawTopPhysicalCovFaceCoeff432 A x (rawTopDirectC3Route432 z i)
    (orderedFaceAxis (f i) 0) (orderedFaceAxis (f i) 1) k (c i)

def rawTopDirectC4Leaf432(A:RawTopPhysicalPotential432 N.val)
    (x:Site N.val)(z:Fin 3→LiftVector)(f:Fin 4→HistTwo)(c:Fin 4→Fin 3)
    (i:Fin 4)(k:ℕ):ℝ:=
  rawTopPhysicalCovFaceCoeff432 A x (rawTopDirectC4Route432 z i)
    (orderedFaceAxis (f i) 0) (orderedFaceAxis (f i) 1) k (c i)

/-- The same prior C3 contribution in ordinary degree 3
and degree 4. Every face has zero constant, so exactly
three placements of coefficient2 in degree4, with the
actual original path transport already INSIDE each leaf. -/
def rawTopDirectC3ChannelLeading432(bank:RawTopDirectC3Bank432)
    (A:RawTopPhysicalPotential432 N.val):ℝ:=
  ∑x:Site N.val,∑'z:Fin 2→LiftVector,
    ∑f:Fin 3→HistTwo,∑c:Fin 3→Fin 3,
      bank z f c*∏i:Fin 3,rawTopDirectC3Leaf432 N A x z f c i 1

def rawTopDirectC3ChannelQuartic432(bank:RawTopDirectC3Bank432)
    (A:RawTopPhysicalPotential432 N.val):ℝ:=
  ∑x:Site N.val,∑'z:Fin 2→LiftVector,
    ∑f:Fin 3→HistTwo,∑c:Fin 3→Fin 3,
      bank z f c*∑j:Fin 3,∏i:Fin 3,
        rawTopDirectC3Leaf432 N A x z f c i (if i=j then 2 else 1)

def rawTopDirectC4ChannelLeading432(bank:RawTopDirectC4Bank432)
    (A:RawTopPhysicalPotential432 N.val):ℝ:=
  ∑x:Site N.val,∑'z:Fin 3→LiftVector,
    ∑f:Fin 4→HistTwo,∑c:Fin 4→Fin 3,
      bank z f c*∏i:Fin 4,rawTopDirectC4Leaf432 N A x z f c i 1

def rawTopDirectC3Leading432(cut center:RawTopOrdinaryCoordinate432 N)(bank:RawTopDirectC3Bank432)
    (A:RawTopPhysicalPotential432 N.val):ℝ:=
  (∑h:RawTopOrdinarySignedChannel432,rawTopDirectC3ChannelLeading432 N bank
    (rawTopOrdinarySignedPotential432 N cut center h A))/
    (Fintype.card RawTopOrdinarySignedChannel432:ℝ)

def rawTopDirectC3Quartic432(cut center:RawTopOrdinaryCoordinate432 N)(bank:RawTopDirectC3Bank432)
    (A:RawTopPhysicalPotential432 N.val):ℝ:=
  (∑h:RawTopOrdinarySignedChannel432,rawTopDirectC3ChannelQuartic432 N bank
    (rawTopOrdinarySignedPotential432 N cut center h A))/
    (Fintype.card RawTopOrdinarySignedChannel432:ℝ)

def rawTopDirectC4Leading432(cut center:RawTopOrdinaryCoordinate432 N)(bank:RawTopDirectC4Bank432)
    (A:RawTopPhysicalPotential432 N.val):ℝ:=
  (∑h:RawTopOrdinarySignedChannel432,rawTopDirectC4ChannelLeading432 N bank
    (rawTopOrdinarySignedPotential432 N cut center h A))/
    (Fintype.card RawTopOrdinarySignedChannel432:ℝ)

end Step17Source.Occupied.Marked
