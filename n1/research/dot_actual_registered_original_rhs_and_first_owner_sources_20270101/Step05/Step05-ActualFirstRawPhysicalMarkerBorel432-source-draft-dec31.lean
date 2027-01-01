import Step05ActualFirstRawCenteredScalarBorel432
import Step05ActualFirstJointFrozenUsedRawMeasurable432
import ActualOwnerOriginalHeldHaar432

/-! Genuine raw physical strength and neutral mark scalar roster
Borel on the same selected joint physical native field. No continuum
source substituted and no per-marker expectation. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 MeasureTheory Matrix
open scoped BigOperators
noncomputable section
variable {Z:Type*}[MeasurableSpace Z]{N:ℕ+}
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩

theorem actualFirstRawNativePaperLinkBorel432 (cut:Paper.Lattice (N*2))
    (U:Z→Config (N*2).val)(hU:Measurable U)(e:Paper.Lattice (N*2)×Fin 4):
    Measurable (fun z=>actualNativeFieldToPaper (N*2) cut (U z) e):=
  HeldHaar.ownerLink_continuous.measurable.comp ((measurable_pi_apply _).comp hU)

theorem actualFirstRawFieldStrengthBorel432 (cut:Paper.Lattice (N*2))
    (U:Z→Config (N*2).val)(hU:Measurable U)(x:Paper.Lattice N)(ρ σ:Fin 4)(a:Fin 3):
    Measurable (fun z=>Paper.fieldStrength (actualNativeFieldToPaper (N*2) cut (U z)) x ρ σ a):=by
  have h1:=actualFirstRawNativePaperLinkBorel432 cut U hU (Paper.fineSite x,ρ)
  have h2:=actualFirstRawNativePaperLinkBorel432 cut U hU (Paper.fineSite x+Paper.unitStep ρ,σ)
  have h3:=actualFirstRawNativePaperLinkBorel432 cut U hU (Paper.fineSite x,σ)
  have h4:=actualFirstRawNativePaperLinkBorel432 cut U hU (Paper.fineSite x+Paper.unitStep σ,ρ)
  have hp:Measurable (fun z=>Paper.plaquette (actualNativeFieldToPaper (N*2) cut (U z))
      (Paper.fineSite x) ρ σ):=(h1.mul h2).mul ((h3.mul h4).inv)
  have hm:Measurable (fun z=>(Paper.plaquette (actualNativeFieldToPaper (N*2) cut (U z))
      (Paper.fineSite x) ρ σ).val):=continuous_subtype_val.measurable.comp hp
  unfold Paper.fieldStrength
  exact ((continuous_trace.measurable.comp (measurable_const.mul hm))).div_const _

theorem actualFirstRawMarkerTermBorel432 (cut:Paper.Lattice (N*2))
    (U:Z→Config (N*2).val)(hU:Measurable U)(m:RawPhysicalMark N)
    (t:RawMarkedTerm N)(ht:t∈markerTerms m):
    Measurable (fun z=>t.scalar (actualNativeFieldToPaper (N*2) cut (U z))):=by
  cases m with
  | strength x ρ σ α a=>
    simp [markerTerms] at ht
    subst t
    exact actualFirstRawFieldStrengthBorel432 cut U hU x ρ σ a
  | bilinear x u=>
    simp only [markerTerms,List.mem_cons,List.mem_flatMap,List.mem_map] at ht
    rcases ht with (ht|⟨a,ha,b,hb,c,hc,ht⟩)
    · subst t;exact measurable_const
    · subst t;exact measurable_const

theorem actualFirstRawWordTermBorel432 (cut:Paper.Lattice (N*2))
    (U:Z→Config (N*2).val)(hU:Measurable U)(l:List (RawPhysicalMark N))
    (t:RawMarkedTerm N)(ht:t∈wordTerms l):
    Measurable (fun z=>t.scalar (actualNativeFieldToPaper (N*2) cut (U z))):=by
  induction l generalizing t with
  | nil=>
    simp [wordTerms] at ht
    subst t;exact measurable_const
  | cons m l ih=>
    simp only [wordTerms,List.mem_flatMap,List.mem_map] at ht
    obtain ⟨a,ha,b,hb,rfl⟩:=ht
    exact (actualFirstRawMarkerTermBorel432 cut U hU m a ha).mul (ih b hb)

theorem actualFirstRawPhysicalWordCenteredNativeBorel432 (cut:Paper.Lattice (N*2))
    (U:Z→Config (N*2).val)(hU:Measurable U)(l:List (RawPhysicalMark N))(S:Finset (Paper.ActualAuthorGeneratedExteriorRead432.Slot N)):
    Measurable (fun z=>XuGap.ActualExteriorCoefficientRead851.actualOutputCoefficient S
      (actualWholeRawCentered N (rawPhysicalWord N l (actualNativeFieldToPaper (N*2) cut (U z))))):=
  actualFirstRawPhysicalCenteredBorel432 l _ S
    (fun t ht=>actualFirstRawWordTermBorel432 cut U hU l t ht)
/-- The actual finite fitted Z_N is held fixed before this original
local Gaussian draw. Its literal profile rows can be used as the
fixed coefficients of the existing physical marked word expansion.
No independent fit or per-marker normalization. -/
theorem actualFirstFittedRawPhysicalCenteredNativeBorel432 {K:Type*}[Fintype K]
    (cut:Paper.Lattice (N*2))(U:Z→Config (N*2).val)(hU:Measurable U)
    (q:K→ℂ)(word:K→List (RawPhysicalMark N))
    (S:Finset (Paper.ActualAuthorGeneratedExteriorRead432.Slot N)):
    Measurable (fun z=>XuGap.ActualExteriorCoefficientRead851.actualOutputCoefficient S
      (actualWholeRawCentered N (∑k,q k • rawPhysicalWord N (word k)
        (actualNativeFieldToPaper (N*2) cut (U z))))):=by
  simp only [actualWholeRawCentered,actualCenteredAuthor,originalCenteredFirstList,
    map_sum,map_smul,smul_eq_mul]
  apply Finset.measurable_sum
  intro k _
  exact measurable_const.mul (actualFirstRawPhysicalWordCenteredNativeBorel432 cut U hU (word k) S)


end
end Step17Source.Occupied.Marked
