import GsAlgebra
import GsFunctional

/-!
# Pointwise positivity by spectral permanence in the closed subalgebra
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState
namespace SectorSpectrum
variable {T : Theory}

variable {X : Type} [TopologicalSpace X] [CompactSpace X]
    {S : StarSubalgebra ℂ (T.H →L[ℂ] T.H)}
    (g : S ≃⋆ₐ[ℂ] C(X,ℂ))

omit [CompactSpace X] in
theorem coordinate_real {B : S} {c : ℝ} (h : Interval T B.val c) (x : X) :
    ((g B x).re : ℂ) = g B x := by
  have b : star B = B := Subtype.ext h.1
  have e : conj (g B x) = g B x := by
    change star (g B) x = _
    rw [← map_star,b]
  exact Complex.ext rfl (Complex.conj_eq_iff_im.mp e).symm

theorem coordinate_interval (b : AlgebraOf T S) (i : Isometry g)
    {B : S} {c : ℝ} (h : Interval T B.val c) (x : X) :
    0 ≤ (g B x).re ∧ (g B x).re ≤ c := by
  haveI := closed_tests b
  have k : B.val.IsPositive := by
    refine ⟨h.1,?_⟩
    intro v
    change 0 ≤ RCLike.re ⟪B.val v,v⟫_ℂ
    rw [inner_re_symm]
    exact (h.2.2 v).1
  have l : g B x ∈ spectrum ℂ B :=
    AlgHom.apply_mem_spectrum ((ContinuousMap.evalAlgHom ℂ ℂ x).comp (g : S →⋆ₐ[ℂ] C(X,ℂ)).toAlgHom) B
  have j : (g B x).re ∈ spectrum ℝ B.val := by
    apply (spectrum.algebraMap_mem_iff ℂ).mp
    change ((g B x).re : ℂ) ∈ spectrum ℂ B.val
    rw [coordinate_real g h,← S.spectrum_eq]
    exact l
  refine ⟨(SpectrumRestricts.nnreal_iff.mp k.spectrumRestricts) _ j,?_⟩
  have r : ‖g B‖ = ‖B‖ := i.norm_map_of_map_zero (map_zero g) B
  exact (Complex.re_le_norm _).trans (((g B).norm_coe_le_norm x).trans (r.le.trans h.2.1))

#print axioms SectorSpectrum.coordinate_real
#print axioms SectorSpectrum.coordinate_interval
end SectorSpectrum
