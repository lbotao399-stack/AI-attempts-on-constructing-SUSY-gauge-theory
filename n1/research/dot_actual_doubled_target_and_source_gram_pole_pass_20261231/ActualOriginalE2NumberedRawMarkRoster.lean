import ActualOriginalE2StartupRawRoster

/-! Literal finite numbered OLD E2 raw source labels, before
any Wick/comparison choice. For a force label, the plaquette
replacement density is stored as its ORIGINAL scalar role
rather than creating an additional vacuum weight. Positive
incidence enforced by the actual four-link roster. -/
noncomputable section
namespace XuGap.ActualMicroscopicRowsU01
open XuGap.ActualFiniteSU2OverlapU01 XuGap.Measured
open XuGap.OriginalMeasure.Occupied
open XuGap.ActualU03StartupGaugeDensity948
open scoped BigOperators Matrix
variable {n:ℕ}[NeZero n]

abbrev OldForwardForceMark (n:ℕ):=Fin 4×Fin 3×Fin 2×OldPlaquetteIndex n
abbrev OldBackwardForceMark (n:ℕ):=Fin 4×Fin 3×Fin 2×Fin 3×OldPlaquetteIndex n
abbrev OldE2RawMark (n:ℕ):=
  Slot n ⊕ ((Slot n×Slot n×Slot n) ⊕
    (OldForwardForceMark n⊕OldBackwardForceMark n))

def actualOldLocalMinusSlot (x:Site n)(a:Fin 3)(b:Fin 2):Slot n:=
  (x,originalMinusIndex b,a)

theorem actualOldLocalMinusSlotCharge (x:Site n)(a:Fin 3)(b:Fin 2):
    originalMinusSlot (actualOldLocalMinusSlot x a b)=true:=by
  fin_cases b <;> decide

def actualOldE2MarkWord (x:Site n):OldE2RawMark n→List (Slot n)
  | .inl i=>[i]
  | .inr (.inl (i,j,k))=>[i,j,k]
  | .inr (.inr (.inl (ν,a,b,p)))=>[actualOldLocalMinusSlot x a b]
  | .inr (.inr (.inr (ν,a,b,c,p)))=>[actualOldLocalMinusSlot x a b]

/-- Ordinary marks use the whole physical normalized startup
scalar role; force marks take the one erased-product
replacement. All roles share the same extensive constant.
No per-mark division by a plaquette factor. -/
def actualOldE2MarkDensityRole (β:ℝ)(U:Config n)(x:Site n):OldE2RawMark n→ℂ
  | .inl _=>(startupGauge β U:ℂ)
  | .inr (.inl _)=>(startupGauge β U:ℂ)
  | .inr (.inr (.inl (ν,a,b,p)))=>
      if p∈actualOldPhysicalDensityHitRoster (x,ν) then
        actualOldStartupNormDensityHit (colorRotation (x,ν) a) β p U else 0
  | .inr (.inr (.inr (ν,a,b,c,p)))=>
      if p∈actualOldPhysicalDensityHitRoster (retreat x ν,ν) then
        actualOldStartupNormDensityHit (colorRotation (retreat x ν,ν) c) β p U else 0

def actualOldE2MarkCoefficient (β h t:ℝ)(U:Config n)(x:Site n)(α:Fin 2):
    OldE2RawMark n→ℂ
  | .inl i=>actualOldE2OrdinaryRow β h t U x α i
  | .inr (.inl (i,j,k))=>actualOldE2OrdinaryTriple β h t U x α i j k
  | .inr (.inr (.inl (ν,a,b,p)))=>
      (1/((h*t:ℝ):ℂ))*gammaSpin ν (originalPlusIndex α) (originalMinusIndex b)*
        (2/(β:ℂ))*(-1/2:ℂ)
  | .inr (.inr (.inr (ν,a,b,c,p)))=>
      (1/((h*t:ℝ):ℂ))*gammaSpin ν (originalPlusIndex α) (originalMinusIndex b)*
        (2/(β:ℂ))*(adjColor (U (retreat x ν,ν))⁻¹ a c:ℂ)*(-1/2:ℂ)

/-- Exact one positive true mark is one coefficient and its
ordered raw word, not the value of an already contracted
matrix element. Keep the same p for its entire derivative
support and normalized startup product. -/
def actualOldE2RawMarkTerm (β h t:ℝ)(U:Config n)(x:Site n)(α:Fin 2)
    (i:OldE2RawMark n):Bra (Slot n):=
  (actualOldE2MarkDensityRole β U x i*actualOldE2MarkCoefficient β h t U x α i) •
    letters ((actualOldE2MarkWord x i).map axis)

/-- Native axis reconstruction of the force singleton, with
the exact literal local minus physical coordinate. -/
theorem actualOldStartupForceRowCoordinate (β h t:ℝ)(U:Config n)(x:Site n)(α:Fin 2):
    actualOldStartupForceRow β h t U x α =
      ∑ν:Fin 4,∑a:Fin 3,∑b:Fin 2,
        ((1/((h*t:ℝ):ℂ))*gammaSpin ν (originalPlusIndex α)
          (originalMinusIndex b)*actualOldStartupForce β U x ν a) •
          axis (actualOldLocalMinusSlot x a b):=by
  funext i
  unfold actualOldStartupForceRow
  by_cases hi:originalMinusSlot i=true
  · simp [hi,actualOldLocalMinusSlot,axis,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ν _
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    split <;> simp <;> ring
  · have hn:∀ a b,actualOldLocalMinusSlot x a b≠i:=by
      intro a b he
      exact hi (he ▸ actualOldLocalMinusSlotCharge x a b)
    simp [hi,axis,hn,Ne.symm]

theorem actualOldStartupForceBraCoordinate (β h t:ℝ)(U:Config n)(x:Site n)(α:Fin 2):
    gen (actualOldStartupForceRow β h t U x α)=
      ∑ν:Fin 4,∑a:Fin 3,∑b:Fin 2,
        ((1/((h*t:ℝ):ℂ))*gammaSpin ν (originalPlusIndex α)
          (originalMinusIndex b)*actualOldStartupForce β U x ν a) •
          gen (axis (actualOldLocalMinusSlot x a b)):=by
  rw [actualOldStartupForceRowCoordinate]
  simp [gen,map_sum,map_smul]

/-- The literal finite numbered mark set before chronological
path assignment. This list includes no auxiliary sample or
post-Wick output choice. -/
theorem actualOldE2RawMarkRosterExact (β h t:ℝ)(U:Config n)(x:Site n)(α:Fin 2):
    actualOldE2NormalizedRawInput β h t U x α=
      ∑ i:OldE2RawMark n,actualOldE2RawMarkTerm β h t U x α i:=by
  unfold actualOldE2NormalizedRawInput actualOldE2OrdinaryBra
  rw [actualOldStartupForceBraCoordinate,actualOldRawSingletonExpansion]
  simp only [actualOldE2RawMarkTerm,Fintype.sum_sum_type,Fintype.sum_prod_type,
    actualOldE2MarkWord,actualOldE2MarkDensityRole,actualOldE2MarkCoefficient,
    List.map_cons,List.map_nil,letters_cons,letters,List.map_nil,List.prod_nil,mul_one,
    mul_smul,smul_add,Finset.smul_sum]
  unfold actualOldStartupForce
  simp only [Finset.sum_filter,Finset.mul_sum,Finset.sum_add_distrib,smul_sum,add_smul,mul_smul]
  -- Reassociate the actual finite raw occurrence sums.
  module

end XuGap.ActualMicroscopicRowsU01
#print axioms XuGap.ActualMicroscopicRowsU01.actualOldE2RawMarkRosterExact
