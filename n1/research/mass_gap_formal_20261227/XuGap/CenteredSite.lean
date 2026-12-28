import XuGap.IdentitySmear

/-!
# Subtracting the condensate in the same moving multiplet

The scalar subtraction only changes the two products. The one-form
and the curl primitive obey the same single-site equations.
-/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped InnerProductSpace ComplexConjugate ENNReal SchwartzMap
namespace XuGap


variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {x : Spatial} {u z : WeylPair} {s a d b : V} {c : ℝ}
    (C : MultipletChart Z F) (h : MovingSite F x u z s a d b)
variable {one : V} (k : ScalarIdentity F one) (v : ℂ)

include k in
theorem MultipletChart.fluctuation (hn : C.normalizedUnit one) :
    C.Centered s (s-v • one) v := by
  intro c _
  simp only [map_sub,map_smul,Pi.sub_apply,Pi.smul_apply,C.unit_band k hn,sub_add_cancel]

include k in
theorem ScalarIdentity.speed_sub (s : V) (x : Spatial) :
    F.speed physicalUnit x (s-v • one) = F.speed physicalUnit x s := by
  simp only [PointMultiplet.speed,PointMultiplet.vector,map_sub,map_smul,k.stationary,
    smul_zero,sub_zero]

include k in
theorem ScalarIdentity.direction_sub (s : V) (u : WeylPair) :
    F.rightHook.direction (s-v • one) u (conj u) = F.rightHook.direction s u (conj u) := by
  simp only [HookFrame.direction,PointMultiplet.rightHook,map_sub,map_smul,k.stationary,
    smul_zero,sub_zero]

include k h in
theorem MovingSite.fluctuation : MovingSite F x u z (s-v • one) a d b where
  scalar t := by rw [map_sub,map_smul,k.even t,h.scalar t,smul_zero,sub_zero]
  current := h.current
  velocity := h.velocity
  primitive := h.primitive
  closed := by
    have hz : F.rightHook.q z one = 0 := by
      simp only [PointMultiplet.rightHook,HookFrame.q,spinEval,LinearMap.add_apply,
        LinearMap.smul_apply,k.closed,smul_zero,add_zero]
    rw [map_sub,map_smul,hz,h.closed,smul_zero,sub_zero]
  first := h.first.trans (k.direction_sub v s u).symm
  along := h.along.trans (k.speed_sub v s x).symm
  curl := h.curl

#print axioms XuGap.MultipletChart.fluctuation
#print axioms XuGap.ScalarIdentity.speed_sub
#print axioms XuGap.ScalarIdentity.direction_sub
#print axioms XuGap.MovingSite.fluctuation

end XuGap
