import GoT.Lib.Band

/-!
# Joint smearing in a closed linear subspace
-/
noncomputable section
open scoped Convolution ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix Filter Topology MeasureTheory
open GoT GoT.Theory
namespace LocalCore
variable {T : Theory} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {ι : Type} [Fintype ι]

open Band

theorem absorb (U : PoincareRep H) (C : Submodule ℂ (ι → H)) (z : ι → H)
    (h : ∀ x, (fun i => U.trans x (z i)) ∈ C) (f : Test) :
    (fun i => smear U f (z i)) ∈ C.topologicalClosure := by
  let K := C.topologicalClosure
  haveI : CompleteSpace K := (Submodule.isClosed_topologicalClosure C).completeSpace_coe
  let a := fun x : E4 => fun i => U.trans x (z i)
  have u : Continuous a := continuous_pi (fun i => U.trans_continuous (z i))
  let b := fun x => (⟨f x • a x,K.smul_mem _ (C.le_topologicalClosure (h x))⟩ : K)
  have c : Continuous b := (f.continuous.smul u).subtype_mk _
  haveI : SecondCountableTopologyEither E4 K := secondCountableTopologyEither_of_left _ _
  have e : Integrable b := by
    refine (f.integrable.norm.mul_const ‖z‖).mono' c.aestronglyMeasurable (Eventually.of_forall ?_)
    intro x
    change ‖f x • a x‖ ≤ ‖f x‖ * ‖z‖
    rw [norm_smul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg z)).mpr
    intro i
    change ‖U.trans x (z i)‖ ≤ ‖z‖
    rw [LinearIsometryEquiv.norm_map]
    exact norm_le_pi_norm z i
  have m : (fun i => smear U f (z i)) = ((∫ x, b x) : K).1 := by
    ext i
    let L : K →L[ℂ] H := (ContinuousLinearMap.proj i).comp K.subtypeL
    exact L.integral_comp_comm e
  rw [m]
  exact (∫ x, b x).property

#print axioms LocalCore.absorb
end LocalCore
