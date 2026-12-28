import XuGap.PointMixed

/-!
# From the exceptional curl and the mixed components to an arbitrary dotted column
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {D : Submodule ℂ H} {G : Superalgebra D} {F : PointMultiplet G V τ}

variable (F : PointMultiplet G V τ) {s B : V} {y z : WeylPair}

/-- The special curl in §4 for the chosen dotted frame. -/
structure SpecialCurl (F : PointMultiplet G V τ) (y z : WeylPair) (B : V) : Prop where
  even : SingleParity F false B
  eq : F.rightHook.p 1 y (F.polarA y 0 y) - F.rightHook.p 0 y (F.polarA y 1 y) =
    F.rightHook.q z B

def PointMultiplet.curlPart (y z : WeylPair) (B : V) (i k : Fin 2) (t : WeylPair) : V :=
  (t 0 * z 1 - t 1 * z 0) • (if i = k then 0 else if i = 1 then B else -B) +
  (y 0 * t 1 - y 1 * t 0) • F.mixedAt y i k

variable {F} (h : PointScalar F s) (a : SpecialCurl F y z B)
  (e : y 0 * z 1 - y 1 * z 0 = 1)

include a in
theorem SpecialCurl.component (i k : Fin 2) :
    F.rightHook.p i y (F.polarA y k y) - F.rightHook.p k y (F.polarA y i y) =
    F.rightHook.q z (if i = k then 0 else if i = 1 then B else -B) := by
  fin_cases i <;> fin_cases k <;> simp [← a.eq]

include e in
theorem spinEval_split (t : WeylPair) (A : Fin 2 → V) :
    spinEval t A = (t 0 * z 1 - t 1 * z 0) • spinEval y A +
      (y 0 * t 1 - y 1 * t 0) • spinEval z A := by
  calc
    _ = (y 0 * z 1 - y 1 * z 0) • spinEval t A := by rw [e,one_smul]
    _ = _ := by unfold spinEval; module

include a e h in
theorem PointScalar.curlPart (i k : Fin 2) (t : WeylPair) :
    F.rightHook.p i t (F.polarA y k y) - F.rightHook.p k y (F.polarA y i t) =
    F.rightHook.q z (F.curlPart y z B i k t) := by
  have p : F.rightHook.p i t =
      (t 0 * z 1 - t 1 * z 0) • F.rightHook.p i y +
      (y 0 * t 1 - y 1 * t 0) • F.rightHook.p i z :=
    spinEval_split e t (F.rightHook.d i)
  have j : F.rightHook.j i t =
      (t 0 * z 1 - t 1 * z 0) • F.rightHook.j i y +
      (y 0 * t 1 - y 1 * t 0) • F.rightHook.j i z :=
    spinEval_split e t (F.rightHook.J i)
  have r : F.polarA y i t =
      (t 0 * z 1 - t 1 * z 0) • F.polarA y i y +
      (y 0 * t 1 - y 1 * t 0) • F.polarA y i z := by
    simp only [PointMultiplet.polarA,j,map_smul,map_add]
    module
  rw [p,r,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.smul_apply,
    map_add,map_smul,map_smul,PointMultiplet.curlPart,map_add,map_smul,map_smul,
    ← a.component,← h.mixedAt e]
  module

#print axioms XuGap.SpecialCurl.component
#print axioms XuGap.spinEval_split
#print axioms XuGap.PointScalar.curlPart

end XuGap
