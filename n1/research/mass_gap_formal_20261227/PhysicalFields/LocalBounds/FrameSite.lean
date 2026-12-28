import LocalBounds.FrameCoordinates
import LocalBounds.FrameSecond
import LocalBounds.TestDescent

/-!
# Four fields at one physical site

This is the compact algebraic identity that will be restricted to time
lines. The only primitive still appearing here is for the special curl.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
open Compose UniformGradient
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5500

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {D : Submodule ℂ H} {S : Superalgebra D} (F : FZ S)
    {z p : Z}
local notation "EndD" => Module.End ℂ D

def Compose.offsetField (z : Z) (w : Spacetime) :=
  rowField F z 0 (firstRow w) + rowField F z 1 (secondRow w)

def Compose.offsetPrimitive (z p : Z) (B : EndD) (w : Spacetime) :=
  rowPrimitive F z p B 0 (firstRow w) + rowPrimitive F z p B 1 (secondRow w)

def Compose.frameFields (z p : Z) (B : EndD) (w : Spacetime) : Fin 4 → EndD :=
  ![F.scalar,nullField F z,offsetField F z w,offsetPrimitive F z p B w]

theorem Compose.offset_first (hz : det z p = 1) (w : Spacetime) :
    spinVariation S p true (offsetField F z w) =
      translationAction (vectorGenerator S w) F.scalar := by
  rw [offsetField,map_add,frame_first F hz,frame_first F hz,vector_action]

theorem Compose.offset_second (hz : det z p = 1) (B : EndD)
    (hB : specialCurl F z = spinVariation S p false B) (w : Spacetime) :
    translationAction (vectorGenerator S w) (nullField F z) =
      translationAction (vectorGenerator S (direction z)) (offsetField F z w) +
        spinVariation S p false (offsetPrimitive F z p B w) := by
  rw [vector_action,null_action,offsetField,offsetPrimitive,map_add,map_add,
    ← frame_second F hz B hB,← frame_second F hz B hB]
  abel

theorem Compose.frame_site (hz : det z p = 1) (B : EndD)
    (hB : specialCurl F z = spinVariation S p false B) (w : Spacetime) :
    siteRelations (spinCharge S p) (vectorGenerator S (direction z))
      (vectorGenerator S w) (frameFields F z p B w) := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [← spin_charge]
    exact frame_chiral F p
  · rw [← spin_charge,null_action]
    exact null_first F hz
  · rw [← spin_charge]
    exact offset_first F hz w
  · rw [← spin_charge]
    exact offset_second F hz B hB w

theorem Compose.offset_linear (w : Spacetime) (z : Z) :
    offsetField F z w =
      z.1 • offsetField F UniformGradient.north w + z.2 • offsetField F UniformGradient.south w := by
  simp only [offsetField,rowField,UniformGradient.north,UniformGradient.south,spinVariation,LinearMap.add_apply,
    LinearMap.smul_apply,one_smul,zero_smul,add_zero,zero_add]
  module

variable [CompleteSpace H] {s : Continuum.Sector D} {m : Continuum.Motion s}
    {g : Continuum.Generators m} {φ : Continuum.Grading s}
    (q : Continuum.Charges g φ)

theorem Compose.generator_act (w : Spacetime) :
    (generatorField g w).act = vectorGenerator q.physical w := by
  change (Continuum.algebra D).val (∑ i, (w i : ℂ) • g.π i) = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun _ _ => rfl

theorem Compose.dotted_act (z : Z) :
    (dottedField q z).act = spinCharge q.physical (perp z) := by
  rw [dottedField,Fin.sum_univ_two]
  rfl

theorem Compose.actual_relations {z : Z} {w : Momentum} (U : Fin 4 → Continuum.Ops D)
    (h : siteRelations (spinCharge q.physical (perp z))
      (vectorGenerator q.physical (direction z)) (vectorGenerator q.physical (coordinates w))
      (fun i => (U i).act)) :
    siteRelations (dottedField q z) (generatorField g (direction z))
      (generatorField g (coordinates w)) U := by
  rw [← dotted_act q,← generator_act q,← generator_act q] at h
  exact ⟨Subtype.ext h.1,Subtype.ext h.2.1,Subtype.ext h.2.2.1,Subtype.ext h.2.2.2⟩

#print axioms XuGap.Compose.offset_first
#print axioms XuGap.Compose.offset_second
#print axioms XuGap.Compose.frame_site
#print axioms XuGap.Compose.offset_linear
#print axioms XuGap.Compose.generator_act
#print axioms XuGap.Compose.dotted_act
#print axioms XuGap.Compose.actual_relations
end XuGap
