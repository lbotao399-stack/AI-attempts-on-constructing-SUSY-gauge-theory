import XuGap.PairInner
import XuGap.ActualRadial

/-!
# Uniform local polynomial approximations for both variations of M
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


structure LowLine (C : MultipletChart Z F) (s a d b : V) : Prop where
  scalar : LowComponent C false s 2
  current : LowComponent C true a (5/2)
  velocity : LowComponent C true d (5/2)
  primitive : LowComponent C false b 3

variable {C} {s a d b : V} {u v : WeylPair}
  (hx : x ≠ 0) (h : LowLine C s a d b)

theorem MultipletChart.scaledM_parts (C : MultipletChart Z F) (x : Spatial) (s a d b : V) :
    C.scaledM x s a d b =
      C.scaledPair x b s 5 - C.scaledPair x s b 5 +
        (C.scaledPair x d a 5 + C.scaledPair x a d 5) := by
  funext e c
  simp only [scaledM,scaledPair,magnify,lineM,smul_add,smul_sub,Pi.add_apply,Pi.sub_apply]

include h hx in
theorem LowLine.inner (hu : spinRay u 0 = 1) :
    InnerSlices Z (1+‖x‖) u (C.scaledM x s a d b) := by
  have h₁ := h.primitive.pair_inner hu h.scalar hx
  have h₂ := h.scalar.pair_inner hu h.primitive hx
  have h₃ := h.velocity.pair_inner hu h.current hx
  have h₄ := h.current.pair_inner hu h.velocity hx
  norm_num at h₁ h₂ h₃ h₄
  rw [C.scaledM_parts]
  exact (h₁.sub h₂).add (h₃.add h₄)

#print axioms XuGap.MultipletChart.scaledM_parts
#print axioms XuGap.LowLine.inner

end XuGap
