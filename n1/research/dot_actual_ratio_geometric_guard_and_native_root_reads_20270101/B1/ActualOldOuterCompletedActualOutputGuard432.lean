import ActualOldSignedActualOutputBadMove432
import ActualOldOuterCompletedScalarResetCovariance432

/-! Direct use of the actual signed positive-output Bad map
in the original complete bank post-outer scalar reset.
The flags are literally actualOutputBadSites, and supports
are physical signed coordinate images, not arbitrary good
predicates. The same genuine completed bank value transport
is still required. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualOutputBadMagnitudeCoverage851
open OriginalActualThreeListArgumentMatrices948 XuGap.ActualFlaggedCorrectionOwner851
open XuGap.ActualExteriorCoefficientRead851
noncomputable section
variable {M:ℕ+}{n:ℕ}[NeZero n]{F B K E Field:Type}
  [Fintype E][LinearOrder E]
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable [LinearOrder (SignedSlot (Slot M.val))]
local notation "Out"=>SignedSlot (Slot M.val)
local notation "Ext"=>ExteriorAlgebra ℂ (Out→₀ℂ)
local notation "Bank"=>ExternalBank (ExtLabel:=E)(Out:=Out)
local notation "Input0"=>Input (n:=n)(m:=M.val)(F:=F)(B:=B)(C:=RegisteredFace M.val)(K:=K)
variable (X0 Xh:Field→Input0)(cut:Paper.Lattice M)(h:ActualFirstSignedChannel432)
variable (hX0:∀U q,(X0 U).cx q=q.1 ∧ (X0 U).cμ q=orderedFaceAxis q.2 0 ∧
  (X0 U).cν q=orderedFaceAxis q.2 1)
variable (hXh:∀U q,(Xh U).cx q=q.1 ∧ (Xh U).cμ q=orderedFaceAxis q.2 0 ∧
  (Xh U).cν q=orderedFaceAxis q.2 1)
variable (ht:∀U,(Xh U).tc=(X0 U).tc)
variable (hV:∀U,(Xh U).V=actualOldOrdinarySignedNativeField432 M cut (X0 U).V h)
variable (S:Finset (NativeSite M.val))
local notation "g"=>actualOldNativeSignedCoord432 (m:=M.val) h
local notation "flags"=>fun U:Field=>actualOutputBadSites (Xh U)
local notation "flags'"=>fun U:Field=>actualOutputBadSites (X0 U)
local notation "S'"=>S.image g

theorem actualOldOuterCompletedActualOutputGoodMove432(U:Field):
    ActualGood (flags U) S↔ActualGood (flags' U) S':=by
  simpa [ActualGood,disjoint_comm] using
    actualOldSignedActualOutputBadDisjoint432 (X0 U) (Xh U) cut h (hX0 U) (hXh U)
      (ht U) (hV U) S

variable (σ:ℂ→+*ℂ)(Φ:Ext→+*Ext)
variable (hc:∀c:ℂ,∀V:Ext,Φ(c•V)=σ c•Φ V)
variable (hEmpty:∀V:Ext,actualOutputCoefficient ∅ (Φ V)=σ(actualOutputCoefficient ∅ V))
variable (identity:Field)(hi:ActualGood (flags identity) S)
local notation "hi'"=>(actualOldOuterCompletedActualOutputGoodMove432 X0 Xh cut h hX0 hXh ht hV S identity).mp hi
variable (f:∀U:Field,ActualGood (flags U) S→Bank)
variable (f':∀U:Field,ActualGood (flags' U) S'→Bank)
variable (hRead:∀U hu hu' I,f' U hu' I=Φ(f U hu I))

/-- No caller-provided final output good equivalence: it
is the literal true Bad set theorem above. The scalar
reset/forced piece follows on the physical output supports. -/
theorem actualOldOuterCompletedActualOutputReset432(short:Bool)(U:Field)(I:Finset E):
    actualChronologicalShortRegularReturn flags' S' identity hi' f' short U I=
      Φ(actualChronologicalShortRegularReturn flags S identity hi f short U I)∧
    actualChronologicalForcedScalarCorrection flags' S' identity hi' f' short U I=
      Φ(actualChronologicalForcedScalarCorrection flags S identity hi f short U I):=
  ⟨actualOldOuterCompletedRetainedScalarMove432 σ Φ hc hEmpty flags flags' S S'
      identity hi hi' f f' (actualOldOuterCompletedActualOutputGoodMove432 X0 Xh cut h
        hX0 hXh ht hV S) hRead short U I,
    actualOldOuterCompletedForcedScalarMove432 σ Φ hc hEmpty flags flags' S S'
      identity hi hi' f f' (actualOldOuterCompletedActualOutputGoodMove432 X0 Xh cut h
        hX0 hXh ht hV S) hRead short U I⟩

end
end Step17Source.Occupied.Marked
