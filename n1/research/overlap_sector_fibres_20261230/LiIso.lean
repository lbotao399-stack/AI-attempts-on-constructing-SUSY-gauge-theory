import LiNorm

/-!
# The weak commutant is linearly isometric to the actual essential supremum space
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

theorem coordinates : IsometryClaim := by
  intro T s X t c y m x S g μ b i r o
  have j (f : Lp ℂ ∞ μ) : ∃ B : S, (g B : X → ℂ) =ᵐ[μ] f := (o _ (Lp.memLp f)).exists
  choose B k using j
  have add (f h : Lp ℂ ∞ μ) : B (f+h) = B f + B h := by
    apply unique_op s b r
    rw [show g (B f + B h) = g (B f) + g (B h) from g.toRingEquiv.map_add' _ _]
    filter_upwards [k (f+h),k f,k h,Lp.coeFn_add f h] with a u v w q
    rw [ContinuousMap.add_apply,u,v,w,q]
    rfl
  have smul (z : ℂ) (f : Lp ℂ ∞ μ) : B (z • f) = z • B f := by
    apply unique_op s b r
    rw [show g (z • B f) = z • g (B f) from g.map_smul' _ _]
    filter_upwards [k (z • f),k f,Lp.coeFn_smul z f] with a u v w
    rw [ContinuousMap.smul_apply,u,v,w]
    rfl
  let L : Lp ℂ ∞ μ →ₗᵢ[ℂ] S :=
    { toFun := B
      map_add' := add
      map_smul' := smul
      norm_map' := fun f => (i.norm_map_of_map_zero (map_zero g) (B f)).symm.trans
        (norm_coord (full_support g s b r) (k f)) }
  have y' : Function.Surjective L := by
    intro C
    have l : MemLp (g C : X → ℂ) ∞ μ := bounded _
    exact ⟨l.toLp _,unique_op s b r ((k _).trans l.coeFn_toLp)⟩
  exact ⟨LinearIsometryEquiv.ofSurjective L y',k,fun _ u =>
    LinearIsometryEquiv.ext fun f => unique_op s b r ((u f).trans (k f).symm)⟩

#print axioms SectorLInfinity.coordinates
end SectorLInfinity
