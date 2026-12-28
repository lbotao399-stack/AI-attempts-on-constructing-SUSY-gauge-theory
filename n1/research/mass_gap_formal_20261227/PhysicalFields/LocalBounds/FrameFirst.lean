import LocalBounds.SiteFrame

/-!
# First descent in every determinant-one dotted frame

No Lorentz action on unbounded operators is needed in this calculation.
We use alternating dotted variations and the scalar FZ component.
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

def Compose.spinVariation (S : Superalgebra D) (z : Z) (b : Bool) :=
  z.1 • S.dotted 0 b + z.2 • S.dotted 1 b

def Compose.spinDerivative (S : Superalgebra D) (i : Fin 2) (y : Z) :=
  y.1 • S.deriv i 0 + y.2 • S.deriv i 1

def Compose.spinCurrent (i : Fin 2) (y : Z) :=
  y.1 • F.J i 0 + y.2 • F.J i 1

def Compose.rowField (z : Z) (i : Fin 2) (y : Z) :=
  F.c₁ • spinVariation S z false (spinCurrent F i y)

def Compose.nullField (z : Z) :=
  conj z.1 • rowField F z 0 z + conj z.2 • rowField F z 1 z

def Compose.nullDerivative (S : Superalgebra D) (z : Z) :=
  conj z.1 • spinDerivative S 0 z + conj z.2 • spinDerivative S 1 z

theorem Compose.frame_alternating (S : Superalgebra D) (z p : Z) (X : EndD) :
    spinVariation S p true (spinVariation S z false X) =
      det z p • S.dotted 1 true (S.dotted 0 false X) := by
  have h := S.descent_dotted 0 1 false X
  have a := S.dotted_square 0 false X
  have b := S.dotted_square 1 false X
  simp only [Bool.not_false] at h a b
  simp only [spinVariation,det,LinearMap.add_apply,LinearMap.smul_apply,
    map_add,map_smul,a,b,eq_neg_of_add_eq_zero_left h]
  module

theorem Compose.frame_chiral (p : Z) : spinVariation S p false F.scalar = 0 := by
  simp only [spinVariation,LinearMap.add_apply,LinearMap.smul_apply,
    F.dotted_scalar,smul_zero,zero_add]

theorem Compose.frame_first (hz : det z p = 1) (i : Fin 2) (y : Z) :
    spinVariation S p true (rowField F z i y) = spinDerivative S i y F.scalar := by
  have a (j : Fin 2) : F.c₁ • S.dotted 1 true (S.dotted 0 false (F.J i j)) =
      S.deriv i j F.scalar := by
    simpa only [FZ.a,map_smul] using F.first_descent i j
  rw [rowField,map_smul,frame_alternating,hz,one_smul]
  simp only [spinCurrent,map_add,map_smul,spinDerivative,
    LinearMap.add_apply,LinearMap.smul_apply,← a]
  module

theorem Compose.null_first (hz : det z p = 1) :
    spinVariation S p true (nullField F z) = nullDerivative S z F.scalar := by
  simp only [nullField,map_add,map_smul,frame_first F hz,nullDerivative,
    LinearMap.add_apply,LinearMap.smul_apply]

theorem Compose.frame_component (hz : det z p = 1) (i : Fin 2) :
    spinVariation S p false (spinCurrent F i z) -
      spinVariation S z false (spinCurrent F i p) =
      F.cX • S.undotted i false F.scalar := by
  calc
    _ = det z p • (S.dotted 1 false (F.J i 0) - S.dotted 0 false (F.J i 1)) := by
      simp only [spinCurrent,spinVariation,LinearMap.add_apply,LinearMap.smul_apply,
        map_add,map_smul,det]
      module
    _ = _ := by rw [hz,one_smul,F.component]

theorem Compose.frame_minus (hz : det z p = 1) (i : Fin 2) :
    rowField F z i p = (1/2:ℂ) • S.undotted i false F.scalar +
      F.c₁ • spinVariation S p false (spinCurrent F i z) := by
  have h : spinVariation S z false (spinCurrent F i p) =
      spinVariation S p false (spinCurrent F i z) - F.cX • S.undotted i false F.scalar := by
    rw [← frame_component F hz i]
    abel
  rw [rowField,h,smul_sub,smul_smul,F.scalar_factor]
  module

#print axioms XuGap.Compose.frame_alternating
#print axioms XuGap.Compose.frame_chiral
#print axioms XuGap.Compose.frame_first
#print axioms XuGap.Compose.null_first
#print axioms XuGap.Compose.frame_component
#print axioms XuGap.Compose.frame_minus
end XuGap
