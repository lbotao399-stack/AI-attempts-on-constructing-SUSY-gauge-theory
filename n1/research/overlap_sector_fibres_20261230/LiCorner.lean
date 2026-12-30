import LiPartial
import LiMultiply

/-!
# Commutativity with the entire corner follows from scalar multiplication
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap ENNReal
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorSpectrum CyclicSpectrum
namespace SectorLInfinity
variable {T : Theory} {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    {S : StarSubalgebra ℂ (T.H →L[ℂ] T.H)} {g : S ≃⋆ₐ[ℂ] C(X,ℂ)}
    {μ : Measure X} {U : Lp ℂ 2 μ →ₗᵢ[ℂ] T.H}

theorem commutes (s : Seed T) (b : AlgebraOf T S) (r : Realization T g μ U)
    {f : X → ℂ} (h : MemLp f ∞ μ) {z : T.H →L[ℂ] T.H} (k : Corner T z) :
    (compress (T := T) U (multiply h)).comp z = z.comp (compress (T := T) U (multiply h)) := by
  obtain ⟨A,⟨l,_⟩,_⟩ := isometry s z k
  let B : S := ⟨A,(b A).mpr l.1⟩
  let W := U.toContinuousLinearMap.adjoint
  apply ContinuousLinearMap.ext
  intro v
  have m : U (W (z v)) = B.val (U (W v)) := by
    unfold W
    rw [inverse_right r,inverse_right r,VacuumCorner.self (k.1 v),agree k l]
  have e := (r.2.2 B (W v) (W (z v))).mpr m
  change U (multiply h (W (z v))) = z (U (multiply h (W v)))
  rw [← l.2 _ (invariant r _)]
  apply (r.2.2 B _ _).mp
  filter_upwards [e,multiply_ae h (W (z v)),multiply_ae h (W v)] with x y c t
  rw [c,t,y,mul_left_comm]

theorem in_corner (s : Seed T) (a : Graded T) (b : AlgebraOf T S)
    (r : Realization T g μ U) {f : X → ℂ} (h : MemLp f ∞ μ) :
    Corner T (compress (T := T) U (multiply h)) :=
  (maximal s a _).mpr ⟨supported r _,fun _ => commutes s b r h⟩

#print axioms SectorLInfinity.commutes
#print axioms SectorLInfinity.in_corner
end SectorLInfinity
