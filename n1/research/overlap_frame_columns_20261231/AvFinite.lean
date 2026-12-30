import AftRot
import WardLib.UnitaryMean
import WardProof.UnitaryDense

/-!
# Finite quadrature for polynomial matrix coefficients
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory GoT.WardLib.UnitaryMean LatticeGap LatticeDag LatticeDag.RingSplit Module
namespace FrameRotation

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

theorem finite_mean [Module.Finite ℂ V] (v : GroupPair → V)
    (p : ∀ l : Module.Dual ℂ V, Pol fun g => l (v g)) :
    ∃ (s : Finset GroupPair) (c : GroupPair → ℂ), ∀ l : Module.Dual ℂ V,
      l (∑ g ∈ s, c g • v g) = m (fun g => l (v g)) := by
  let S := Submodule.span ℂ (Set.range v)
  let w : GroupPair → S := fun g => ⟨v g, Submodule.subset_span (Set.mem_range_self g)⟩
  let b := Module.finBasis ℂ S
  let a := fun i g => b.repr (w g) i
  have h (i) : Pol (a i) := by
    obtain ⟨l,hl⟩ := (b.coord i).exists_extend
    have e : a i = fun g => l (v g) := by
      funext g
      exact (DFunLike.congr_fun hl (w g)).symm
    rw [e]
    exact p l
  let z : S := ∑ i, m (a i) • b i
  obtain ⟨c,hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp z.property
  refine ⟨c.support,c,fun l => ?_⟩
  rw [show ∑ g ∈ c.support, c g • v g = (z : V) from hc]
  let L := l.comp S.subtype
  have e : (fun g => l (v g)) = fun g => ∑ i, a i g * L (b i) := by
    funext g
    have t := congrArg L (b.sum_repr (w g))
    simp only [map_sum,map_smul,smul_eq_mul] at t
    exact t.symm
  change L z = _
  rw [e,m_sum _ h]
  simp only [z,map_sum,map_smul,smul_eq_mul]

#print axioms FrameRotation.finite_mean
end FrameRotation
