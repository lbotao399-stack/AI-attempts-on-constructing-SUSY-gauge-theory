import XuGap.MagneticComparison
import XuGap.FinitePart

/-!
# Neutral Wilson coefficient before averaging

Extract the vector first. The orbit of its finite part is closed under one
fixed charge even when the individual coefficients have no ordinary limits.
-/
noncomputable section
open MeasureTheory Filter Topology Set
namespace XuGap
namespace EnergyUnits

variable {G E F Y I J : Type*} [Group G] [MeasurableSpace G]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    [AddCommGroup Y] [Module ℂ Y]
    {P : Separated I E} {Q : Separated J F}
    {M : MovingProbes P (atTop : Filter ℝ)} {N : MovingProbes Q (atTop : Filter ℝ)}
    {R : NeutralRing G E F Y} {m : E →ₗ[ℂ] ℂ} {ξ ξP : ℂ}
    (C : PeriodicComparison R M N m ξ ξP) (fp : FinitePart)

theorem vector_part (d : ℝ → E) : ∃ x, fp.HasValue d x := by
  let b := Module.finBasis ℂ E
  let f := fun i t => b.repr (d t) i
  have h : (fun t => ∑ i, f i t • b i) = d := funext fun t => b.sum_repr (d t)
  exact ⟨_,h ▸ fp.expansion Finset.univ f b⟩

theorem closed_part {x : E} (h : fp.HasValue C.d x) (g : G) :
    R.q (R.act g x) = 0 :=
  h.covariant (LinearMap.toContinuousLinearMap (R.q.comp (R.act g)))
    (fp.of_limit (C.rotated_closed g))

variable [MeasurableMul G] [NormedSpace ℝ E] [NormedSpace ℝ F]

omit [MeasurableMul G] [NormedSpace ℝ F] [FiniteDimensional ℂ F] in
theorem neutral_map (R : NeutralRing G E F Y) :
    ∃ a : E →L[ℂ] E, ∀ x, a x = R.average x := by
  letI := FiniteDimensional.complete ℂ E
  let a : E →ₗ[ℂ] E := {
    toFun := R.average
    map_add' := by
      intro v w
      simp only [NeutralRing.average, map_add]
      exact integral_add (R.integrable v) (R.integrable w)
    map_smul' := by
      intro z v
      simp only [NeutralRing.average, map_smul, RingHom.id_apply]
      exact integral_smul _ _ }
  exact ⟨LinearMap.toContinuousLinearMap a,fun _ => rfl⟩

theorem exact_part :
    ∃ y : Y, fp.HasValue (fun t => R.average (C.d t)) (R.b y) := by
  obtain ⟨x,h⟩ := vector_part fp C.d
  letI := FiniteDimensional.complete ℂ F
  have hz : R.q (R.average x) = 0 := by
    rw [R.test_average]
    simp only [closed_part C fp h,integral_zero]
  obtain ⟨y,hy⟩ := R.exactness _ (R.invariant x) hz
  obtain ⟨a,e⟩ := neutral_map R
  have k := h.map a
  simp only [e] at k
  exact ⟨y,hy.symm ▸ k⟩

#print axioms XuGap.EnergyUnits.vector_part
#print axioms XuGap.EnergyUnits.closed_part
#print axioms XuGap.EnergyUnits.neutral_map
#print axioms XuGap.EnergyUnits.exact_part
end EnergyUnits
end XuGap
