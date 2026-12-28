import XuGap.PrimitiveRay

/-!
# Both terms in the actual primitive have boost weight two
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F}

variable [MeasurableSpace Λ] {B : SpinKinematics Z.action}
    {R : SpinSlots 1 5 →ₗ[ℂ] V} (A : SpinMultiplet C B R)
    {u v : WeylPair} {g : Λ} {c : ℝ}
    (h : B.matrix g u = (c:ℂ) • v)
    (k : B.matrix g (spinPartner u) = (c:ℂ)⁻¹ • spinPartner v)
    (hc : c ≠ 0)

include h k hc in
theorem SpinMultiplet.primitive_on_ray (x : WeylPair) :
    A.act g (F.movingPrimitive (spinRay x) u (spinPartner (conj u)) (R (dottedQuartic u))) =
      (c:ℂ)^4 • F.movingPrimitive (Z.action.position g (spinRay x))
        v (spinPartner (conj v)) (R (dottedQuartic v)) := by
  have hl : spinWedge u x = (c:ℂ) * spinWedge v (B.matrix g x) := by
    rw [← (B.proper g).wedge u x,h,spinWedge_scale_left]
  have hr : spinWedge (B.matrix g x) (spinPartner v) =
      (c:ℂ) * spinWedge x (spinPartner u) := by
    rw [← (B.proper g).wedge x (spinPartner u),k,spinWedge_scale_right,
      mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr hc)]
  rw [B.position_ray,spinPartner_conj,spinPartner_conj,F.primitive_ray,F.primitive_ray,
    map_add,map_smul,map_smul,A.quartic,A.mixed,h,dottedQuartic_scale,map_smul,F.mixed_scale,
    hl,hr,map_mul,map_mul,Complex.conj_ofReal]
  module

include h k hc in
theorem SpinMultiplet.primitive (w : Momentum) :
    A.act g (F.movingPrimitive w u (spinPartner (conj u)) (R (dottedQuartic u))) =
      (c:ℂ)^4 • F.movingPrimitive (Z.action.position g w)
        v (spinPartner (conj v)) (R (dottedQuartic v)) := by
  refine spinRay_extend (P := fun w =>
    A.act g (F.movingPrimitive w u (spinPartner (conj u)) (R (dottedQuartic u))) =
      (c:ℂ)^4 • F.movingPrimitive (Z.action.position g w)
        v (spinPartner (conj v)) (R (dottedQuartic v))) ?_ ?_ ?_
    (A.primitive_on_ray h k hc) w
  · simp [PointMultiplet.movingPrimitive,spinEval,directionRead]
  · intro w x hw hx
    simp only [PointMultiplet.movingPrimitive,spinEval,map_add,directionRead_add,
      smul_add,map_smul] at *
    linear_combination (norm := module) hw + hx
  intro r w hw
  simp only [PointMultiplet.movingPrimitive,spinEval,map_add,directionRead_real,map_smul] at hw ⊢
  linear_combination (norm := module) (r:ℂ) • hw

#print axioms XuGap.SpinMultiplet.primitive_on_ray
#print axioms XuGap.SpinMultiplet.primitive

end XuGap
