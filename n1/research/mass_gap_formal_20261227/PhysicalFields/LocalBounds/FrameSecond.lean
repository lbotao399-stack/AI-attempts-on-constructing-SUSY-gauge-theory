import LocalBounds.FrameFirst

/-!
# Mixed and special curls in a determinant-one frame

The null field has only a plus dotted component. Its curl with an
arbitrary displacement therefore needs one special primitive and two
fully explicit mixed primitives. The coefficient of each is the
corresponding two-by-two determinant.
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

theorem Compose.frame_mixed (S : Superalgebra D) (p : Z) (i : Fin 2) (X : EndD) :
    spinVariation S p false (S.undotted i true X) +
      S.undotted i false (spinVariation S p true X) = (2:ℂ) • spinDerivative S i p X := by
  have k (j : Fin 2) := S.descent_mixed i j true X
  simp only [Bool.not_true] at k
  simp only [spinVariation,spinDerivative,LinearMap.add_apply,LinearMap.smul_apply,
    map_add,map_smul,eq_sub_of_add_eq (k 0),eq_sub_of_add_eq (k 1)]
  module

theorem Compose.frame_commute (S : Superalgebra D) (p z : Z) (X : EndD) :
    spinVariation S p false (nullDerivative S z X) =
      nullDerivative S z (spinVariation S p false X) := by
  simp only [spinVariation,nullDerivative,spinDerivative,LinearMap.add_apply,LinearMap.smul_apply,
    map_add,map_smul,S.dotted_deriv]
  module

theorem Compose.null_commute (S : Superalgebra D) (z : Z) (i : Fin 2) (X : EndD) :
    S.undotted i false (nullDerivative S z X) =
      nullDerivative S z (S.undotted i false X) := by
  simp only [nullDerivative,spinDerivative,LinearMap.add_apply,LinearMap.smul_apply,
    map_add,map_smul,S.undotted_deriv]

def Compose.mixedField (z : Z) (i : Fin 2) :=
  (1/2:ℂ) • S.undotted i true (nullField F z) -
    F.c₁ • nullDerivative S z (spinCurrent F i z)

theorem Compose.frame_mixed_curl (hz : det z p = 1) (i : Fin 2) :
    spinDerivative S i p (nullField F z) - nullDerivative S z (rowField F z i p) =
      spinVariation S p false (mixedField F z i) := by
  have h := frame_mixed S p i (nullField F z)
  rw [null_first F hz,null_commute] at h
  rw [mixedField,map_sub,map_smul,map_smul,frame_commute,eq_sub_of_add_eq h,
    frame_minus F hz,map_add,map_smul,map_smul]
  module

def Compose.specialCurl (z : Z) :=
  spinDerivative S 1 z (rowField F z 0 z) - spinDerivative S 0 z (rowField F z 1 z)

def Compose.plusWeight (z : Z) (i : Fin 2) := if i = 0 then -conj z.2 else conj z.1

theorem Compose.frame_plus_curl (z : Z) (i : Fin 2) :
    spinDerivative S i z (nullField F z) - nullDerivative S z (rowField F z i z) =
      plusWeight z i • specialCurl F z := by
  fin_cases i <;> simp [nullField,nullDerivative,plusWeight,specialCurl,map_add,map_smul] <;> module

theorem Compose.frame_row (hz : det z p = 1) (y : Z) :
    det y p * z.1 + det z y * p.1 = y.1 ∧ det y p * z.2 + det z y * p.2 = y.2 := by
  have h (a : ℂ) := congrArg (fun b : ℂ => b*a) hz
  simp only [one_mul] at h
  unfold det at *
  constructor
  · exact (show _ = (z.1*p.2-z.2*p.1)*y.1 by ring).trans (h y.1)
  · exact (show _ = (z.1*p.2-z.2*p.1)*y.2 by ring).trans (h y.2)

theorem Compose.derivative_split (S : Superalgebra D) (hz : det z p = 1)
    (i : Fin 2) (y : Z) (X : EndD) :
    spinDerivative S i y X =
      det y p • spinDerivative S i z X + det z y • spinDerivative S i p X := by
  obtain ⟨l,r⟩ := frame_row hz y
  simp only [spinDerivative,LinearMap.add_apply,LinearMap.smul_apply]
  rw [← l,← r]
  module

theorem Compose.row_split (hz : det z p = 1) (i : Fin 2) (y : Z) :
    rowField F z i y = det y p • rowField F z i z + det z y • rowField F z i p := by
  obtain ⟨l,r⟩ := frame_row hz y
  simp only [rowField,spinCurrent,map_add,map_smul]
  rw [← l,← r]
  module

def Compose.rowPrimitive (z p : Z) (B : EndD) (i : Fin 2) (y : Z) :=
  det y p • plusWeight z i • B + det z y • mixedField F z i

theorem Compose.frame_second (hz : det z p = 1) (B : EndD)
    (hB : specialCurl F z = spinVariation S p false B) (i : Fin 2) (y : Z) :
    spinDerivative S i y (nullField F z) - nullDerivative S z (rowField F z i y) =
      spinVariation S p false (rowPrimitive F z p B i y) := by
  have h := frame_plus_curl F z i
  rw [hB] at h
  rw [rowPrimitive,map_add,map_smul,map_smul,map_smul,
    ← frame_mixed_curl F hz,derivative_split S hz i y,row_split F hz i y,
    map_add,map_smul,map_smul,← h]
  module

#print axioms XuGap.Compose.frame_mixed
#print axioms XuGap.Compose.frame_commute
#print axioms XuGap.Compose.null_commute
#print axioms XuGap.Compose.frame_mixed_curl
#print axioms XuGap.Compose.frame_plus_curl
#print axioms XuGap.Compose.frame_row
#print axioms XuGap.Compose.derivative_split
#print axioms XuGap.Compose.row_split
#print axioms XuGap.Compose.frame_second
end XuGap
