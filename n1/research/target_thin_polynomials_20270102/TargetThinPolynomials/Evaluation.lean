import TargetThinPolynomials.DualGrowth

/-! Ordinary scalar measurements of the infinite bare polynomial separate its finite-dimensional range. No norm on the infinite Grassmann algebra is chosen. -/

namespace TargetThinPolynomials
noncomputable section
open Paper Matrix MeasureTheory TargetReconstruction TargetGenerationWords TargetThinVolume
open scoped Matrix.Norms.L2Operator ComplexOrder SchwartzMap
variable {p : ℕ → ℝ} {K : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}
  {X : RawArray p K Z} {m n : ℕ} {c : SU2 → ℝ} {β : ℝ}

open TargetThinGluino
open TargetThinNull TargetThinAnnihilator
variable {F : ℕ → ℕ → Bare →ₗ[ℂ] Bare} {ι : Bare →ₗ[ℂ] X.R}
open Filter Topology
variable {z : ℕ → ℝ} {E : Type*} [NormedAddCommGroup E] {a b : ℕ → E}
def bareRead (M : Submodule ℂ Bare) (U : TargetReconstruction.Links)
    (g : Module.Dual ℂ Gluinos) : Module.Dual ℂ M where
  toFun v := g (v.1.1 U)
  map_add' _ _ := map_add g _ _
  map_smul' _ _ := map_smul g _ _

theorem bare_scalar {M : Submodule ℂ Bare} [Module.Finite ℂ M] (hz : Tendsto z atTop atTop)
    (f : ℕ → M)
    (h : ∀ U g, slow z (fun n => bareRead M U g (f n))) (k : Module.Dual ℂ M) :
    slow z (fun n => k (f n)) := by
  refine all_forms hz f (fun v hv => ?_) k
  apply Subtype.ext
  apply Subtype.ext
  funext U
  exact (Module.forall_dual_apply_eq_zero_iff ℂ (v.1.1 U)).mp
    (fun g => hv (bareRead M U g) (h U g))

theorem on_frame (hz : Tendsto z atTop atTop)
    {f : ℕ → ℕ → Bare} (h : framed f)
    (hs : ∀ (U : TargetReconstruction.Links) (g : Module.Dual ℂ Gluinos),
      slow z (fun n => g ((f m n).1 U))) :
    ∃ (k : ℕ) (v : Fin k → Bare) (a : ℕ → Fin k → ℂ),
      (∀ i, slow z (fun n => a n i)) ∧
      (∀ n, ∑ i, a n i • v i = f m n) := by
  obtain ⟨M, hM, hm⟩ := h
  letI : Module.Finite ℂ M := Module.Finite.iff_fg.mpr hM
  letI : Module.Free ℂ M := Module.Free.of_divisionRing ℂ M
  let b := Module.finBasis ℂ M
  let y : ℕ → M := fun n => ⟨f m n, hm m n⟩
  refine ⟨_,fun i => M.subtype (b i), fun n i => b.repr (y n) i,
    fun i => bare_scalar hz y hs (b.coord i), fun n => ?_⟩
  have e := congrArg M.subtype (b.sum_repr (y n))
  simp only [map_sum, map_smul] at e
  exact e

end
end TargetThinPolynomials

#print axioms TargetThinPolynomials.bareRead
#print axioms TargetThinPolynomials.bare_scalar
#print axioms TargetThinPolynomials.on_frame
