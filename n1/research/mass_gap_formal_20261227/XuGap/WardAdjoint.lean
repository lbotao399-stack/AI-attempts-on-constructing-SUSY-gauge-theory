import XuGap.CoreCutTest
import XuGap.WeakVariation

/-!
# Adjointability of the commutators used for translation normalization
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
variable (C : MultipletChart Z F)
variable {f : HookFn} {v : V} {d : ℝ}


theorem ContinuumSector.raised_adjoint (Z : ContinuumSector J Λ ι) (j : HookIdx) :
    CoreAdjoint (Z.fields.raisedP j) (Z.fields.raisedP j) := by
  unfold ContinuumFields.raisedP
  split
  · exact Z.symmetric j
  intro x y
  rw [LinearMap.neg_apply,LinearMap.neg_apply,inner_neg_left,inner_neg_right,Z.symmetric j x y]

omit [CompleteSpace H] in
theorem CoreAdjoint.probe {D : Submodule ℂ H} {A B X Y : Module.End ℂ D}
    (h : CoreAdjoint A B) (e : CoreAdjoint X Y) :
    ∃ U, CoreAdjoint (probeWord A X) U := by
  rw [probeWord_apply]
  exact ⟨_,((e.mul h).sub (h.mul e)).factor Complex.I⟩

omit [CompleteSpace H] in
theorem probeWord_commute {D : Submodule ℂ H} {A X Y : Module.End ℂ D}
    (h : probeWord A X = probeWord A Y) : Commute (X-Y) A := by
  have e := sub_eq_zero.mpr h
  rw [← map_sub,probeWord_apply] at e
  exact sub_eq_zero.mp ((smul_eq_zero.mp e).resolve_left Complex.I_ne_zero)

#print axioms XuGap.ContinuumSector.raised_adjoint
#print axioms XuGap.CoreAdjoint.probe
#print axioms XuGap.probeWord_commute

end XuGap
