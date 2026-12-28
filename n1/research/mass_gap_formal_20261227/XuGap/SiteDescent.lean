import XuGap.SingleParity
import XuGap.ChartOrbit

/-!
# The current and one moving insertion

The site fields are vectors in the original multiplet. The four
relations concern a single point and involve no separated product.
The scalar can be the uncentered field or its fluctuation.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {D : Submodule ℂ H} {G : Superalgebra D} {F : PointMultiplet G V τ}
    {p : Bool} {u v : V}

def PointMultiplet.rayCurrent (F : PointMultiplet G V τ) (u : WeylPair) :=
  (-1/(2*F.cX)) • onRay F.rightHook.currentForm u

def PointMultiplet.oneForm (F : PointMultiplet G V τ) (w : Momentum) :
    WeylPair →ₗ[ℂ] V :=
  spinColumn fun i => (-1/(2*F.cX)) • F.bar i
    (∑ j, (w j : ℂ) • pauliRead j (fun k => F.J k.1 k.2))

theorem PointMultiplet.current_odd (F : PointMultiplet G V τ) (z : WeylPair) :
    SingleParity F true (F.rayCurrent z) := by
  intro t
  simp only [rayCurrent,onRay,HookFrame.currentForm,spinColumn,spinEval,
    PointMultiplet.rightHook,LinearMap.coe_mk,AddHom.coe_mk,
    LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,F.hbar,
    Bool.not_true,Bool.not_false,F.hJ,if_true,map_zero,smul_zero,add_zero]

theorem PointMultiplet.oneForm_odd (F : PointMultiplet G V τ) (w : Momentum) (z : WeylPair) :
    SingleParity F true (F.oneForm w z) := by
  intro t
  simp only [oneForm,spinColumn,spinEval,LinearMap.coe_mk,AddHom.coe_mk,
    map_add,map_smul,F.hbar,Bool.not_true,Bool.not_false,map_sum,pauliRead_map,
    F.hJ,if_true,pauliRead_zero,smul_zero,Finset.sum_const_zero,map_zero,add_zero]

variable [CompleteSpace H] {Λ ι : Type} [Group Λ] [TopologicalSpace Λ]
    {J : JointSpectrum H} {Z : ContinuumSector J Λ ι}
    {B : PointMultiplet Z.fields.susy V τ}

theorem MultipletChart.ray_current (C : MultipletChart Z B) (z : WeylPair) :
    C.full (B.rayCurrent z) = onRay C.primary z := by
  rw [PointMultiplet.rayCurrent,map_smul]
  rfl

#print axioms XuGap.PointMultiplet.current_odd
#print axioms XuGap.PointMultiplet.oneForm_odd
#print axioms XuGap.MultipletChart.ray_current

end XuGap
