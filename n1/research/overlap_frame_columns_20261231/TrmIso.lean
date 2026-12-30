import TrmLimit

/-!
# An exact intertwiner from finite-dimensional limits of transported actions
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory GoT.WardLib.UnitaryMean LatticeGap LatticeDag LatticeDag.RingSplit Module
namespace FrameRotation

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]

theorem eventually_equiv (D : ℕ → Module.End ℂ W)
    (h : ∀ x, Tendsto (fun i => D i x) atTop (𝓝 x)) :
    ∀ᶠ i in atTop, Function.Bijective (D i) := by
  let b := Module.finBasis ℂ W
  have t : Tendsto (fun i j => D i (b j)) atTop (𝓝 (fun j => b j)) :=
    tendsto_pi_nhds.mpr fun j => h (b j)
  filter_upwards [t.eventually b.linearIndependent.eventually] with i hi
  suffices a : Function.Injective (D i) from ⟨a,LinearMap.injective_iff_surjective.mp a⟩
  apply (injective_iff_map_eq_zero (D i)).mpr
  intro v hv
  have a := congrArg (D i) (b.sum_repr v)
  simp only [map_sum,map_smul,hv] at a
  have e := Fintype.linearIndependent_iff.mp hi _ a
  exact b.repr.injective (by ext j;rw [e];simp)

theorem exact_transport {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {ρ : GroupPair →* Module.End ℂ V} (h : Regular ρ) (J : ℕ → V ≃ₗ[ℂ] W)
    {a : GroupPair → Module.End ℂ W} (l : Joint (fun i => inFrame ρ (J i)) a) :
    ∃ E : V ≃ₗ[ℂ] W, ∀ u x, E (ρ u x) = a u (E x) := by
  obtain ⟨s,c,p⟩ := finite_projection h
  have e := paired_limit_ident s c l (fun i => paired_self p (J i))
  let D := fun i => paired s c (inFrame ρ (J i)) a
  have near (x : W) : Tendsto (fun i => D i x) atTop (𝓝 x) := by
    have t := paired_limit s c l (const_joint a) (tendsto_const_nhds (x := x))
    rw [e] at t
    exact t
  obtain ⟨i,hi⟩ := (eventually_equiv D near).exists
  let H := LinearEquiv.ofBijective (D i) hi
  refine ⟨(J i).trans H.symm,fun u x => ?_⟩
  apply H.injective
  change H (H.symm (J i (ρ u x))) = H (a u (H.symm (J i x)))
  rw [H.apply_symm_apply]
  have a' := target_equivariant s c l (fun i j => paired_equivariant p (J i) (J j))
    i u (H.symm (J i x))
  change H (a u (H.symm (J i x))) = inFrame ρ (J i) u (H (H.symm (J i x))) at a'
  rw [a',H.apply_symm_apply,apply_frame,LinearEquiv.symm_apply_apply]

#print axioms FrameRotation.eventually_equiv
#print axioms FrameRotation.exact_transport
end FrameRotation
