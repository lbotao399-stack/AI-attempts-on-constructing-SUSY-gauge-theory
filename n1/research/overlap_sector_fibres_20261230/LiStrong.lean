import LiProjection
import SzDense

/-!
# The vacuum tests strong convergence of projections in the weak commutant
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

variable {ι : Type} {F : Filter ι} {P : ι → T.H →L[ℂ] T.H}

theorem local_limit (s : Seed T) (l : ∀ i, Single T (P i))
    (a : Tendsto (fun i => P i T.Ω) F (𝓝 0))
    {v : T.U.smooth} (k : v ∈ T.localVectors) (w : T.U.smooth) :
    Tendsto (fun i => ⟪(w : T.H),P i (v : T.H)⟫_ℂ) F (𝓝 0) := by
  obtain ⟨A,h,rfl⟩ := (vector_iff v).mp k
  obtain ⟨D,_,e⟩ := dual s h
  have y (i : ι) : ⟪(w : T.H),P i (A T.Ω : T.H)⟫_ℂ = ⟪(D w : T.H),P i T.Ω⟫_ℂ := by
    obtain ⟨u,_,j⟩ := MixedVacuum.action s (l i)
    rw [j A h,e]
    have t : P i (T.Ω : T.H) = u := j 1 (unit_poly T)
    rw [t]
  simp_rw [y]
  simpa only [inner_zero_right] using (tendsto_const_nhds (x := (D w : T.H))).inner a

theorem strong_limit (s : Seed T) (l : ∀ i, Single T (P i))
    (p : ∀ i, (P i).adjoint = P i ∧ P i * P i = P i)
    (a : Tendsto (fun i => ⟪(T.Ω : T.H),P i T.Ω⟫_ℂ) F (𝓝 0)) (v : T.H) :
    Tendsto (fun i => P i v) F (𝓝 0) := by
  have y := vector_limit p a
  have k (u : T.U.smooth) (h : u ∈ T.localVectors) (w : T.H) :
      Tendsto (fun i => ⟪w,P i (u : T.H)⟫_ℂ) F (𝓝 ⟪w,(0 : T.H)⟫_ℂ) := by
    refine SectorLimit.extend_test s (fun i => contraction p i u) ?_ w
    intro z _
    rw [inner_zero_right]
    exact local_limit s l y h z
  apply vector_limit p
  rw [← inner_zero_right (𝕜 := ℂ) v]
  refine SectorLimit.extend_test s (fun i => contraction p i v) ?_ v
  intro u h
  have e (i : ι) : ⟪(u : T.H),P i v⟫_ℂ = ⟪P i u,v⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_left,(p i).1]
  simp_rw [e]
  simpa using (k u h v).star

#print axioms SectorLInfinity.local_limit
#print axioms SectorLInfinity.strong_limit
end SectorLInfinity
