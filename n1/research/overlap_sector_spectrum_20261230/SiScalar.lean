import SiFar

/-!
# Different values force every matrix element of a weak intertwiner to vanish
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorSymmetry SectorSpectrum SectorValue
namespace SectorSign
variable {T : Theory}

variable {Y : Theory} {c d : ℂ}

theorem far_bra (r : PureValue Y d) {f : Test} (k : HasCompactSupport f)
    (j : (∫ x, f x) = 1) (a : ∀ x, f x = conj (f x))
    (u : Y.H) (w : Y.U.smooth) :
    Tendsto (fun t =>
      ⟪(Y.field (Y.star Y.φ) (Deriv.tr (MixedVacuum.ray t) f) w : Y.H),u⟫_ℂ)
      atTop (𝓝 (d * ⟪(w : Y.H),u⟫_ℂ)) := by
  have e : ⟪(Y.field (Y.star Y.φ) f Y.Ω : Y.H),(Y.Ω : Y.H)⟫_ℂ = d :=
    (r.1.field_star Y.φ f f a Y.Ω Y.Ω).symm.trans (r.2.2.2.2 f k j)
  simpa [e,mul_comm] using (far_field r (Y.star Y.φ) k w u).star

theorem matrix_zero (r : PureValue T c) (s : PureValue Y d) (ne : c ≠ d)
    {B : T.H →L[ℂ] Y.H} (q : WeakMap T Y B)
    {v : T.U.smooth} (p : v ∈ T.localVectors)
    {w : Y.U.smooth} (o : w ∈ Y.localVectors) :
    ⟪(w : Y.H),B (v : T.H)⟫_ℂ = 0 := by
  obtain ⟨f,k,j,a⟩ := unit_test
  have y := far_field r T.φ k v (B.adjoint (w : Y.H))
  have e (t : ℝ) := q (Deriv.tr (MixedVacuum.ray t) f) (Deriv.tr (MixedVacuum.ray t) f)
    (OddLocal.compact_tr _ k _) (fun x => a (x - MixedVacuum.ray t)) _ p _ o
  rw [r.2.2.2.2 f k j] at y
  simp_rw [ContinuousLinearMap.adjoint_inner_left,e] at y
  have h := tendsto_nhds_unique y (far_bra s k j a (B (v : T.H)) w)
  exact (mul_eq_zero.mp ((sub_mul _ _ _).trans (sub_eq_zero.mpr h))).resolve_left
    (sub_ne_zero.mpr ne)

#print axioms SectorSign.far_bra
#print axioms SectorSign.matrix_zero
end SectorSign
