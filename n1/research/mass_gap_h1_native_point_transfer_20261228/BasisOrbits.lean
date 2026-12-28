import D4Bridge.CountableOrbitGap
import XuGap.TensorLaw

/-! Recover the common spin factor and finite orbit span from the transformation of pure powers in each tensor copy. -/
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
    {K : TensorBasis V} {A : Λ →* Module.End ℂ V}

def basisTurns (B : SpinKinematics Z.action) (A : Λ →* Module.End ℂ V) (K : TensorBasis V) :
    Prop := ∀ g k u z, A g (K.inject k (spinPairPower _ _ u z)) =
      K.inject k (spinPairPower _ _ (B.matrix g u) (dottedMap (B.matrix g) z))

variable (h : basisTurns B A K)

include h in
theorem basis_factors : spinFactors B A := by
  intro g l e
  apply K.ext
  intro k x
  refine LinearMap.congr_fun (f := (A g).comp (K.inject k))
    (g := (A l).comp (K.inject k)) ?_ x
  apply spinPair_ext
  intro u z
  simp only [LinearMap.comp_apply,h g,h l,e]

include h in
theorem basis_copy (k : K.L.copy) (x : K.space k) (g : Λ) :
    A g (K.inject k x) ∈ LinearMap.range (K.inject k) := by
  let U := LinearMap.range (K.inject k)
  have r : (U.mkQ.comp (A g)).comp (K.inject k) = 0 := by
    apply spinPair_ext
    intro u z
    simp only [LinearMap.comp_apply,h g,LinearMap.zero_apply]
    exact (Submodule.Quotient.mk_eq_zero U).mpr (LinearMap.mem_range_self _ _)
  exact (Submodule.Quotient.mk_eq_zero U).mp (LinearMap.congr_fun r x)

include h in
theorem basis_orbits : finiteFamily A id := by
  intro v
  let T := (K.basis.repr v).support
  let U (i : T) := LinearMap.range (K.inject i.val.1)
  refine ⟨⨆ i, U i,inferInstance,fun g => ?_⟩
  rw [← K.decompose v,map_sum]
  apply Submodule.sum_mem
  rintro ⟨k,i⟩ hi
  rw [map_smul,← K.inject_unit]
  exact Submodule.smul_mem _ _
    ((le_iSup U (⟨⟨k,i⟩,hi⟩ : T)) (basis_copy h k _ g))

#print axioms XuGap.NativeSchwartz.basisTurns
#print axioms XuGap.NativeSchwartz.basis_factors
#print axioms XuGap.NativeSchwartz.basis_copy
#print axioms XuGap.NativeSchwartz.basis_orbits
end XuGap.NativeSchwartz
