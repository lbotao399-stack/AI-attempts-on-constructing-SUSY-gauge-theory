import XuGap.TestReality

/-!
# Relating the charged current to its other Weyl orientation
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
variable (C : MultipletChart Z F) (e : GapScale) {x y : Spatial}

variable {C} {s f b : V} {v : ℂ} {u z : WeylPair}
  {K : WeylPair →ₗ[ℂ] ℝ → H →L[ℂ] H} {w : Momentum} {R S : ℝ} {χ : CompactTransfer}
open ContinuousLinearMap
variable {c δ : ℝ}

theorem PointMultiplet.even_j (i : Fin 2) (u : WeylPair) :
    SingleParity F false (F.rightHook.j i u) ∧ SingleParity F false (F.leftHook.j i u) := by
  constructor <;> intro t <;>
    simp [HookFrame.j,spinEval,PointMultiplet.rightHook,PointMultiplet.leftHook,F.hJ]

variable (h : C.realTests)
include h

theorem MultipletChart.realTests.polar (i : Fin 2) (u : WeylPair) (c : ℝ) :
    adjoint (C.full (F.rightHook.j i (conj u)) c) = C.full (F.leftHook.j i u) c := by
  simp only [PointMultiplet.rightHook,PointMultiplet.leftHook,HookFrame.j,spinEval,
    map_add,map_smul,Pi.add_apply,Pi.smul_apply,map_smulₛₗ,h.current]
  simp

theorem MultipletChart.realTests.current_action (i : Fin 2) (u : WeylPair) (hc : 0 ≤ c) :
    adjoint (C.full (F.rightHook.q (conj u) (F.rightHook.j i (conj u))) c) =
      Complex.I • C.full (F.leftHook.q u (F.leftHook.j i u)) c := by
  rw [C.polar_bar (PointMultiplet.even_j i (conj u)).1 (conj u) hc,
    C.polar_Q (PointMultiplet.even_j i u).2 u hc,starRingEnd_self_apply,
    bandAct_adjoint,Z.bar_adjoint,h.polar]

theorem MultipletChart.realTests.column (i : Fin 2) (u : WeylPair) (hc : 0 ≤ c) :
    adjoint (C.primary (spinUnit i) (conj u) (conj u) c) =
      Complex.I • C.secondary (spinUnit i) u u c := by
  rw [primary,secondary,current_diag,current_diag,Pi.smul_apply,Pi.smul_apply,
    map_smulₛₗ,h.current_action i u hc,map_div₀,map_neg,map_one,map_mul,map_ofNat,
    smul_comm]

#print axioms XuGap.PointMultiplet.even_j
#print axioms XuGap.MultipletChart.realTests.polar
#print axioms XuGap.MultipletChart.realTests.current_action
#print axioms XuGap.MultipletChart.realTests.column

end XuGap
