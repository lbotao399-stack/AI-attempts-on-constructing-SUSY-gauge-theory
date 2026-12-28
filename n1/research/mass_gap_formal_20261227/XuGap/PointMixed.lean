import XuGap.PointPolar

/-!
# Mixed components of the moving curl with the same complementary charge
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {D : Submodule ℂ H} {G : Superalgebra D} {F : PointMultiplet G V τ}

variable (F : PointMultiplet G V τ)

/-- One dotted polarization of the one-form in §4. -/
def PointMultiplet.polarA (y : WeylPair) (i : Fin 2) (t : WeylPair) : V :=
  (-1/(2*F.cX)) • F.rightHook.q y (F.rightHook.j i t)

/-- The mixed component in the order (i,minus), (k,plus). -/
def PointMultiplet.mixedAt (y : WeylPair) (i k : Fin 2) : V :=
  (1/2:ℂ) • F.Q i (F.polarA y k y) -
    (-1/(2*F.cX)) • F.rightHook.p k y (F.rightHook.j i y)

theorem PointMultiplet.polar_commute (y z : WeylPair) (i : Fin 2) (v : V) :
    F.rightHook.q z (F.rightHook.p i y v) =
    F.rightHook.p i y (F.rightHook.q z v) := by
  have d (j k : Fin 2) : F.bar j (F.deriv i k v) = F.deriv i k (F.bar j v) :=
    F.leftHook.commute j k i v
  simp only [HookFrame.q,HookFrame.p,rightHook,spinEval,LinearMap.add_apply,
    LinearMap.smul_apply,map_add,map_smul,d]
  module

theorem PointMultiplet.undotted_commute (y : WeylPair) (i k : Fin 2) (v : V) :
    F.Q i (F.rightHook.p k y v) = F.rightHook.p k y (F.Q i v) := by
  have d (j : Fin 2) : F.Q i (F.deriv k j v) = F.deriv k j (F.Q i v) :=
    F.rightHook.commute i k j v
  simp only [HookFrame.p,rightHook,spinEval,LinearMap.add_apply,LinearMap.smul_apply,
    map_add,map_smul,d]

variable {F} {s : V} {y z : WeylPair} (h : PointScalar F s)
  (e : y 0 * z 1 - y 1 * z 0 = 1)

include h e in
theorem PointScalar.column (i : Fin 2) (t : WeylPair) :
    F.rightHook.q z (F.polarA y i t) = F.rightHook.p i t s := by
  have a (j : Fin 2) := h.polar_first e i j
  simp only [map_smul] at a
  change F.rightHook.q z ((-1/(2*F.cX)) • F.rightHook.q y
    (t 0 • F.J i 0 + t 1 • F.J i 1)) =
    (t 0 • F.deriv i 0 + t 1 • F.deriv i 1) s
  simp only [map_smul,map_add,LinearMap.add_apply,LinearMap.smul_apply]
  rw [← a 0,← a 1]
  module

include h e in
theorem PointScalar.mixedAt (i k : Fin 2) :
    F.rightHook.p i z (F.polarA y k y) - F.rightHook.p k y (F.polarA y i z) =
    F.rightHook.q z (F.mixedAt y i k) := by
  have b := F.rightHook.polar_bracket z i (F.polarA y k y)
  rw [h.column e] at b
  change F.rightHook.q z (F.Q i _) + F.Q i (F.rightHook.p k y s) = _ at b
  rw [F.undotted_commute] at b
  have m : F.polarA y i z =
      (1/2:ℂ) • F.Q i s + (-1/(2*F.cX)) • F.rightHook.q z (F.rightHook.j i y) :=
    h.polar_minus e i
  rw [m,PointMultiplet.mixedAt,map_sub,map_smul,map_smul,F.polar_commute,
    map_add,map_smul,map_smul]
  linear_combination (norm := module) (-1/2:ℂ) • b

#print axioms XuGap.PointMultiplet.polar_commute
#print axioms XuGap.PointMultiplet.undotted_commute
#print axioms XuGap.PointScalar.column
#print axioms XuGap.PointScalar.mixedAt

end XuGap
