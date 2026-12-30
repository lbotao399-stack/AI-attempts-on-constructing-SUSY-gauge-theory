import Paper.CenterLocal
import Paper.Penalized
import Paper.Spacing

/-! # Real logarithms of the centered Majorana factors on fine gauge fields

The determinant input can be complex. Positivity fixes the sign,
and the modulus gives a real site density with half the bound.
We read locality on the original gauge links, before the two-link map. -/
namespace Paper.Center
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder
noncomputable section
variable {N : ℕ+}

/-- Both choices of coarse variable have the same conclusion for
the normalized fluctuation factor. Neither uses the full vacuum as divisor. -/
def LocalFactor (K : GaugeField (N*3) → FieldOp (N*3)) (A r : ℝ) : Prop :=
  ∃ w : GaugeField (N*3*2) → Lattice (N*3) → ℝ,
  (∀ U ∈ backgrounds N,
    berezin (gaussian (onSpin chargeConj*K (fermionLinks U)))/massIntegral (N*3) =
      (Real.exp (∑ x, w U x) : ℂ)) ∧
  (∀ U ∈ backgrounds N, ∀ x, ‖w U x‖ ≤ A/2) ∧
  ∀ U ∈ backgrounds N, ∀ V ∈ backgrounds N, ∀ x R, AgreeNear (fineSite x) (2*R+1) U V →
      ‖w U x-w V x‖ ≤ A/2*r^R

lemma real_log {K : GaugeField (N*3) → FieldOp (N*3)} {A r : ℝ}
    (h : Controlled (fermionLinks '' backgrounds N) K (1/2^30) A r)
    (positive : ∀ U ∈ backgrounds N,
      let z := berezin (gaussian (onSpin chargeConj*K (fermionLinks U)))/massIntegral (N*3)
      0<z ∧ z^2=(K (fermionLinks U)).det) : LocalFactor K A r := by
  obtain ⟨w,f,b,g⟩ := h.determinant
  have mem (U) (hu : U ∈ backgrounds N) : fermionLinks U ∈ fermionLinks '' backgrounds N :=
    ⟨U,hu,rfl⟩
  refine ⟨fun U x => (w (fermionLinks U) x).re/2,fun U hu => ?_,fun U hu x => ?_,fun U hu V hv x R a => ?_⟩
  · rw [← Finset.sum_div,← Complex.re_sum]
    exact Majorana.half (positive U hu).1 ((positive U hu).2.trans (f _ (mem U hu)))
  · rw [Real.norm_eq_abs,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact div_le_div_of_nonneg_right ((Complex.abs_re_le_norm _).trans (b _ (mem U hu) x)) (by norm_num)
  · rw [← sub_div,← Complex.sub_re,Real.norm_eq_abs,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),
      div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right ((Complex.abs_re_le_norm _).trans
      (g _ (mem U hu) _ (mem V hv) x R a.fermion)) (by norm_num)

/-- Uniform real logarithms for both centered fluctuation integrals. -/
theorem local_factors :
    ∃ A r : ℝ, 0 < A ∧ 0 < r ∧ r < 1 ∧ ∀ (N : ℕ+) (cut : Lattice (N*3)),
      LocalFactor (discarded cut) A r ∧ LocalFactor (penalized cut) A r := by
  obtain ⟨A,r,p,q,s,h⟩ := controlled
  refine ⟨A,r,p,q,s,fun N cut => ⟨real_log (h N cut).1 ?_,real_log (h N cut).2 ?_⟩⟩
  · intro U hu
    rw [(fits cut U).1]
    have t := integrate cut U hu
    exact ⟨t.2.1,t.2.2.1⟩
  · intro U hu
    rw [(fits cut U).2]
    have t := penalty_integral cut U hu
    exact ⟨t.1,t.2.1⟩

end
end Paper.Center
