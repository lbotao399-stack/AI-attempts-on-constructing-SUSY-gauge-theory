import LiCorner
import LiUniform

/-!
# Reading the lifted multiplier on the constant one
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

theorem diagonal : DiagonalClaim := by
  intro T s a X t m S g μ b r U j f h
  obtain ⟨A,⟨l,_⟩,_⟩ := isometry s _ (in_corner s a b j h)
  let B : S := ⟨A,(b A).mpr l.1⟩
  haveI : IsProbabilityMeasure μ := r.2.1
  have w : MemLp (fun _ : X => (1 : ℂ)) 2 μ := memLp_const _
  let v := w.toLp (fun _ => (1 : ℂ))
  have e : U (multiply h v) = B.val (U v) := by
    rw [show B.val (U v) = _ from l.2 _ (invariant j v)]
    change _ = U (multiply h (U.toContinuousLinearMap.adjoint (U v)))
    rw [inverse_left (T := T)]
  have q : (g B : X → ℂ) =ᵐ[μ] f := by
    filter_upwards [(j.2.2 B v _).mpr e,multiply_ae h v,
      show (v : X → ℂ) =ᵐ[μ] (fun _ => 1) from w.coeFn_toLp] with x e₁ e₂ k
    have o := e₁.symm.trans e₂
    rwa [k,mul_one,mul_one] at o
  exact ⟨B,q,fun _ y => unique_op s b r (y.trans q.symm)⟩

#print axioms SectorLInfinity.diagonal
end SectorLInfinity
