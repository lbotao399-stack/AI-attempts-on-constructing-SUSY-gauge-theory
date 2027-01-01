import ActualOriginalCurrentEquationBareRead
import ActualOriginalE2PlaquetteDensityHit

/-! Exact separation before old chronological marked expansion:
E2 has ONE replaced physical plaquette density factor and a
one-slot raw source, OR ordinary original density with the
actual trace/contact singleton or ordered triple. No force
divided by a collar and no second gaugeFactor. -/
noncomputable section
namespace XuGap.ActualMicroscopicRowsU01
open XuGap.ActualFiniteSU2OverlapU01 XuGap.Measured
open XuGap.OriginalMeasure.Occupied ExteriorAlgebra
open scoped BigOperators Matrix
variable {n:ℕ}[NeZero n]

def actualOldE2ForceRow (β h t:ℝ)(U:Config n)(x:Site n)(α:Fin 2):Slot n→ℂ:=
  fun i=>if originalMinusSlot i then
    (1/((h*t:ℝ):ℂ))*
      ∑ν:Fin 4,∑a:Fin 3,∑b:Fin 2,
        gammaSpin ν (originalPlusIndex α) (originalMinusIndex b)*
          (if (x,originalMinusIndex b,a)=i then originalWeightedForce β U x ν a else 0)
    else 0

def actualOldE2OrdinaryRow (β h t:ℝ)(U:Config n)(x:Site n)(α:Fin 2):Slot n→ℂ:=
  fun i=>if originalMinusSlot i then
    (1/((h*t:ℝ):ℂ))*
      ∑ν:Fin 4,∑a:Fin 3,∑b:Fin 2,
        let j:Slot n:=(x,originalMinusIndex b,a)
        let d:=originalSymmetricDiracStrike U x ν a
        gammaSpin ν (originalPlusIndex α) (originalMinusIndex b)*
          ((2/(β:ℂ))*
              ((if j=i then (1/2:ℂ)*Matrix.trace d else 0)-d j i))
    else 0

def actualOldE2OrdinaryTriple (β h t:ℝ)(U:Config n)(x:Site n)(α:Fin 2)
    (i j k:Slot n):ℂ:=
  if i.1=x ∧ originalTripleChargeMinus i j k then
    (1/(β:ℂ))*(1/((h*t:ℝ):ℂ))*
      ∑ν:Fin 4,gammaSpin ν (originalPlusIndex α) i.2.1*
        (charge*originalSymmetricDiracStrike U x ν i.2.2 : Op n) j k
  else 0

theorem actualOldE2WeightedRowSplit (β h t:ℝ)(U:Config n)(x:Site n)(α:Fin 2):
    originalWeightedE2Row β h t U x α =
      actualOldE2ForceRow β h t U x α+
        gaugeFactor β U • actualOldE2OrdinaryRow β h t U x α:=by
  funext i
  unfold originalWeightedE2Row actualOldE2ForceRow actualOldE2OrdinaryRow
  by_cases hi:originalMinusSlot i=true
  · simp only [hi,if_true,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_add,
      Finset.sum_add_distrib,Finset.mul_sum]
    simp only [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro ν _
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    ring
  · simp [hi]

theorem actualOldE2WeightedTripleSplit (β h t:ℝ)(U:Config n)(x:Site n)(α:Fin 2)
    (i j k:Slot n):
    originalWeightedE2Triple β h t U x α i j k =
      gaugeFactor β U*actualOldE2OrdinaryTriple β h t U x α i j k:=by
  unfold originalWeightedE2Triple actualOldE2OrdinaryTriple
  split <;> simp <;> ring

def actualOldE2OrdinaryBra (β h t:ℝ)(U:Config n)(x:Site n)(α:Fin 2):Bra (Slot n):=
  gen (actualOldE2OrdinaryRow β h t U x α)+
    ∑ i:Slot n,∑ j:Slot n,∑ k:Slot n,
      actualOldE2OrdinaryTriple β h t U x α i j k •
        (gen (axis i)*gen (axis j)*gen (axis k))

theorem actualOldE2WeightedBraSplit (β h t:ℝ)(U:Config n)(x:Site n)(α:Fin 2):
    originalWeightedE2Bra β h t U x α=
      gen (actualOldE2ForceRow β h t U x α)+
        gaugeFactor β U • actualOldE2OrdinaryBra β h t U x α:=by
  unfold originalWeightedE2Bra actualOldE2OrdinaryBra
  rw [actualOldE2WeightedRowSplit]
  simp only [gen,map_add,map_smul,actualOldE2WeightedTripleSplit,
    smul_add,Finset.smul_sum,mul_smul,add_assoc]

/-- Exact true field-order physical reading: the ordinary
trace and triple retain the original scalar once; the force
has one different density factor. The finite density-hit
roster in ActualOriginalE2PlaquetteDensityHit expands each
forceRow coefficient with the original actual true incident
plaquette. This is not an assertion of all-order norm. -/
theorem actualOldE2PhysicalSourceSplit (β h t:ℝ)(U:Config n)(x:Site n)(α:Fin 2)
    (W:Bra (Slot n)):
    originalE2Read β h t U x α W=
      centeredField U (gen (actualOldE2ForceRow β h t U x α)*W)+
      gaugeFactor β U*centeredField U (actualOldE2OrdinaryBra β h t U x α*W):=by
  unfold originalE2Read
  rw [actualOldE2WeightedBraSplit,add_mul,smul_mul_assoc,map_add,map_smul,smul_eq_mul]

/-- All actual one-slot field coefficients expand into the
literal ordered raw physical coordinate words, before Wick.
The dependent label for a force density hit is its true
positive plaquette plus the actual raw coordinate and all
retained read paths, not a separate gauge sample. -/
theorem actualOldRawSingletonExpansion (f:Slot n→ℂ):
    gen f=∑ i:Slot n,f i • gen (axis i):=by
  have hf:f=∑i:Slot n,f i • axis i:=by
    ext j
    simp [axis]
  conv_lhs => rw [hf]
  simp [gen,map_sum,map_smul]

end XuGap.ActualMicroscopicRowsU01
#print axioms XuGap.ActualMicroscopicRowsU01.actualOldE2PhysicalSourceSplit
