import LiTail
import LiScalar
import LiStrong
import LiPvmClaim

/-!
# Strong additivity on all vectors, for countably many almost disjoint events
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap ENNReal
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorSpectrum CyclicSpectrum
namespace SectorLInfinity
variable {T : Theory}

theorem additive : AdditiveClaim := by
  intro T s X t m S g μ b r P p ι c E d w v
  let D : Finset ι → S := fun l => P (⋃ i, E i) - ∑ i ∈ l, P (E i)
  have q (l : Finset ι) : (D l).val.adjoint = (D l).val ∧
      (D l).val * (D l).val = (D l).val := by
    obtain ⟨A,a,u,_⟩ := remainder s b r p d w l
    change P A = D l at u
    rw [← u]
    obtain ⟨k,j⟩ := event_at s b r p a
    exact ⟨congrArg Subtype.val k,congrArg Subtype.val j⟩
  have e (l : Finset ι) (x : T.H) :
      (D l).val x = (P (⋃ i, E i)).val x - ∑ i ∈ l, (P (E i)).val x := by
    change (P (⋃ i, E i)).val x - (∑ i ∈ l, P (E i)).val x = _
    rw [sum_apply (T := T)]
  have j := sum_mass s b r p d w
  have u : Tendsto (fun l => ⟪(T.Ω : T.H),(D l).val T.Ω⟫_ℂ) atTop (𝓝 0) := by
    simp_rw [e,inner_sub_right,inner_sum]
    simpa only [sub_self] using (tendsto_const_nhds
      (x := ⟪(T.Ω : T.H),(P (⋃ i, E i)).val T.Ω⟫_ℂ)).sub j
  have k := strong_limit s (P := fun l => (D l).val) (fun l => (b _).mp (D l).2) q u v
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have z := tendsto_zero_iff_norm_tendsto_zero.mp k
  simp_rw [e,norm_sub_rev ((P (⋃ i, E i)).val v)] at z
  exact z

#print axioms SectorLInfinity.additive
end SectorLInfinity
