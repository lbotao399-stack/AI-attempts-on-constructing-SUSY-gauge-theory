import XuGap.OrbitalLift

/-!
# Transverse evaluation vectors are fixed in the harmonic representation

Use the identity theorem first on Cartesian coordinates and then
on the mode space.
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

variable {C} [MeasurableSpace Λ] {B : SpinKinematics Z.action} {u v z d t : WeylPair}
  {s l a b f : V} {w : Momentum} {g : Λ} {p : Bool} {n : ℕ}
variable {R : PointLorentz C B} (r : RestAxes B u)

variable {α : Type} {G : SphereFlows α} {ρ : SphereLaw} [Fintype α]
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {A : AngleModes ρ G E}
variable (D : OrbitalLift A B)

include D in
omit [FiniteDimensional ℂ E] in
theorem OrbitalLift.real_axis (ht : w 0 = 0) (hp : ⟪w,spinRay u⟫_ℝ = 0) (t : ℝ) :
    ((D.path r).realTurn t).rot w = w := by
  ext j
  apply Complex.ofReal_injective
  apply mul_left_cancel₀ (wickHalf_zero j)
  rw [← D.cartesian]
  let f := fun z : ℂ => ∑ k,
    (D.path r).xyz (z * Complex.I) j k * (wickHalf 0 k * (w k:ℂ))
  have hf : Differentiable ℂ f :=
    Differentiable.sum (fun k _ => (((D.path r).rows j k).comp
      (differentiable_id.mul_const Complex.I)).mul_const _)
  have e := entire_real_axis hf (differentiable_const _)
    (fun t => D.physical_entry r ht hp t j)
  have h := congrFun e (t / Complex.I)
  simpa only [f,div_mul_cancel₀ _ Complex.I_ne_zero] using h

theorem OrbitalLift.fixed {ω : UnitSphere₃} (ht : ω.val 0 = 0)
    (hp : ⟪ω.val,spinRay u⟫_ℝ = 0) (t : ℝ) :
    D.T (r.returnBoost t) (A.eval ω) = A.eval ω := by
  rw [← D.continueModes]
  exact (D.path r).fixes ω (D.real_axis r ht hp) _

#print axioms XuGap.OrbitalLift.real_axis
#print axioms XuGap.OrbitalLift.fixed

end XuGap
