import D4Bridge.FiniteRepresentatives

/-! Restrict the action to each finite orbit span. No topology on the whole field space is needed. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped ComplexConjugate ENNReal Classical
variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F}

variable [MeasurableSpace Λ] {B : SpinKinematics Z.action}
variable {A : Λ →* Module.End ℂ V}

variable (S : Submodule ℂ V) (inv : ∀ g : Λ, ∀ x ∈ S, A g x ∈ S)

def orbitRep : Λ →* Module.End ℂ S where
  toFun g := (A g).restrict (p := S) (fun {x} hx => inv g x hx)
  map_one' := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    change A 1 (v:V) = (v:V)
    rw [map_one,Module.End.one_apply]
  map_mul' g l := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    change A (g*l) (v:V) = A g (A l (v:V))
    rw [map_mul,Module.End.mul_apply]

include inv in
theorem restrict_factors (fact : spinFactors B A) : spinFactors B (orbitRep S inv) := by
  intro g l e
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  change A g (v:V) = A l (v:V)
  rw [fact g l e]

include inv in
theorem restrict_shears (c : continuousShears B A) : continuousShears B (orbitRep S inv) := by
  obtain ⟨L,e⟩ := S.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr S.subtype_injective)
  intro v p
  have eq : ∀ y : S, L (S.subtype y) = y := fun y => LinearMap.congr_fun e y
  have k := c (v:V) (p.comp L)
  change Continuous (fun z => p (L (S.subtype (orbitRep S inv (upperLift B z) v)))) at k
  simp only [eq] at k
  exact k

theorem finite_shear (fact : spinFactors B A) (c : continuousShears B A)
    (fin : finiteSpinOrbits A) : shearPolynomial B A := by
  intro v
  obtain ⟨U,hU,hv,h⟩ := fin v
  let e := (Module.finBasis ℂ U).equivFun
  letI := NormedAddCommGroup.induced U _ e e.injective
  letI := NormedSpace.induced ℂ U _ e
  have j := finite_vector (restrict_factors U h fact) (restrict_shears U h c) ⟨v,hv⟩ U.subtype
  obtain ⟨n,p,q,w,k⟩ := series_terms j
  refine ⟨n,p,q,w,fun g z b => ?_⟩
  rw [fact g (upperLift B z) (b.trans (upper_matrix B z).symm)]
  exact k z

#print axioms XuGap.NativeSchwartz.orbitRep
#print axioms XuGap.NativeSchwartz.restrict_factors
#print axioms XuGap.NativeSchwartz.restrict_shears
#print axioms XuGap.NativeSchwartz.finite_shear
end XuGap.NativeSchwartz
