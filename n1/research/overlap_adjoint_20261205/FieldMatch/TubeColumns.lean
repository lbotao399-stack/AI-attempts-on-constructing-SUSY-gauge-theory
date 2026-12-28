import TubePlanes

/-! # Finite coefficient space of the physical current with its original phase -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits

set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5400

open Metric Compose UniformGradient
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {J : JointSpectrum H} {d e r k : ℝ}
    {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {G ι : Type} [Group G] [TopologicalSpace G]
    {Z₀ : ContinuumSector J G ι} {F : PointMultiplet Z₀.fields.susy V τ}
    {C : MultipletChart Z₀ F} {x y : H}



abbrev TubeSlots := Fin 2 → Fin 2 → Fin 2 → ℂ

def tubeWeights (u : WeylPair) : TubeSlots :=
  fun i j l => u i * (conj u j * conj u l)

def tubeRows (A : SpinForm V) : TubeSlots →ₗ[ℂ] V where
  toFun r := ∑ i, ∑ j, ∑ l, r i j l • A (spinUnit i) (spinUnit j) (spinUnit l)
  map_add' r s := by simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' c r := by
    simp only [Pi.smul_apply,smul_eq_mul,mul_smul,Finset.smul_sum,RingHom.id_apply]

theorem tube_rows (A : SpinForm V) (u : WeylPair) :
    tubeRows A (tubeWeights u) = onRay A u := by
  change (∑ i, ∑ j, ∑ l, tubeWeights u i j l • A (spinUnit i) (spinUnit j) (spinUnit l)) =
    A u (conj u) (conj u)
  conv_rhs =>
    arg 1
    arg 1
    rw [← spinUnit_expansion u]
  simp only [tubeWeights,Fin.sum_univ_two,map_add,map_smul,LinearMap.add_apply,
    LinearMap.smul_apply]
  have e (B : WeylPair →ₗ[ℂ] V) : B (conj u) =
      conj u 0 • B (spinUnit 0) + conj u 1 • B (spinUnit 1) := by
    conv_lhs => rw [← spinUnit_expansion (conj u)]
    rw [map_add,map_smul,map_smul]
  have f (B : WeylPair →ₗ[ℂ] WeylPair →ₗ[ℂ] V) : B (conj u) =
      conj u 0 • B (spinUnit 0) + conj u 1 • B (spinUnit 1) := by
    conv_lhs => rw [← spinUnit_expansion (conj u)]
    rw [map_add,map_smul,map_smul]
  simp only [f,e,LinearMap.add_apply,LinearMap.smul_apply]
  module

def tubeCurrent (F : PointMultiplet Z₀.fields.susy V τ) :=
  (-1/(2*F.cX)) • tubeRows F.rightHook.currentForm

theorem tube_current (F : PointMultiplet Z₀.fields.susy V τ) (u : WeylPair) :
    tubeCurrent F (tubeWeights u) = F.rayCurrent u := by
  rw [tubeCurrent,LinearMap.smul_apply,tube_rows]
  rfl

def tubeChannels : Submodule ℂ TubeSlots := Submodule.span ℂ (range tubeWeights)

theorem tube_weight_mem (u : WeylPair) : tubeWeights u ∈ tubeChannels :=
  Submodule.subset_span (mem_range_self _)

theorem tube_weight_cont : Differentiable ℝ tubeWeights := by
  refine differentiable_pi.mpr fun i => differentiable_pi.mpr fun j =>
    differentiable_pi.mpr fun l => ?_
  change Differentiable ℝ (fun u : WeylPair => u i * (conj (u j) * conj (u l)))
  have a (k : Fin 2) : Differentiable ℝ (fun u : WeylPair => u k) :=
    (ContinuousLinearMap.proj k : WeylPair →L[ℝ] ℂ).differentiable
  exact (a i).mul ((Complex.conjCLE.differentiable.comp (a j)).mul
    (Complex.conjCLE.differentiable.comp (a l)))

theorem tube_channel_tangent (u : ℝ → WeylPair) (hu : DifferentiableAt ℝ u 0) :
    ∃ b ∈ tubeChannels, HasDerivAt (fun t => tubeWeights (u t)) b 0 := by
  have h := ((tube_weight_cont (u 0)).comp 0 hu).hasDerivAt
  refine ⟨_,?_,h⟩
  apply tubeChannels.closed_of_finiteDimensional.mem_of_tendsto h.tendsto_slope_zero
  filter_upwards with t
  rw [← Complex.coe_smul]
  exact tubeChannels.smul_mem _ (tubeChannels.sub_mem (tube_weight_mem _) (tube_weight_mem _))

#print axioms XuGap.EnergyUnits.tube_rows
#print axioms XuGap.EnergyUnits.tube_current
#print axioms XuGap.EnergyUnits.tube_weight_mem
#print axioms XuGap.EnergyUnits.tube_weight_cont
#print axioms XuGap.EnergyUnits.tube_channel_tangent

end EnergyUnits
end XuGap
