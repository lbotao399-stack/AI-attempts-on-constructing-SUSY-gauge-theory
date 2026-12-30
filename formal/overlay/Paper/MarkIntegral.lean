import Paper.FineSource
import Paper.FreeEdge

/-! # A scalar mark on the fine grid

The mark multiplies a polynomial independent of the fine field.
The conditional source factors through a real integral. -/

namespace Paper.Retained
open MeasureTheory Module
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {N : ℕ+} (w : Weight N) (h : GaugeField (N*2) → ℝ)

def marked (V : GaugeField N) : ℝ :=
  ∫ U, w.density (insert V U) * h (insert V U) ∂gaugeMeasure (N*2)

theorem scalar (X : Grassmann N) (V : GaugeField N) :
    source w (fun U => (h U : ℂ) • X) V = (marked w h V : ℂ) • X := by
  simp only [source,map_smul,smul_eq_mul,← mul_assoc,← Complex.ofReal_mul,integral_mul_const,
    integral_complex_ofReal,marked,mul_smul,← Finset.smul_sum]
  exact congrArg (fun z => (marked w h V : ℂ) • z) ((finBasis ℂ (Grassmann N)).sum_repr X)

lemma marked_nonneg (q : ∀ U, 0 ≤ h U) (V : GaugeField N) : 0 ≤ marked w h V :=
  integral_nonneg fun _ => mul_nonneg (w.nonneg _) (q _)

lemma marked_continuous (a : Continuous h) : Continuous (marked w h) := by
  have m := continuous_parametric_integral_of_continuous
    (μ:=gaugeMeasure (N*2)) (f:=fun V U => w.density (insert V U)*h (insert V U))
    ((w.continuous.mul a).comp insert_continuous) isCompact_univ
  simp only [setIntegral_univ] at m
  exact m

lemma marked_tame (a : Continuous h) (X : Grassmann N) :
    Tame (fun U => (h U : ℂ) • X) := by
  intro φ
  have c : Continuous fun U => φ ((h U : ℂ) • X) := by
    simp only [map_smul,smul_eq_mul]
    exact (Complex.continuous_ofReal.comp a).mul continuous_const
  obtain ⟨C,p⟩ := isCompact_univ.exists_bound_of_continuousOn c.continuousOn
  exact ⟨c.measurable,C,fun U => p _ (Set.mem_univ U)⟩

lemma marked_positive (a : Continuous h) (q : ∀ U, 0 ≤ h U)
    (V : GaugeField N) {U : GaugeField (N*2)} (f : fermionLinks U=V)
    (p : 0 < w.density U) (r : 0 < h U) : 0 < marked w h V := by
  have e : insert V U=U := by
    rw [← f]
    funext ⟨y,i⟩
    by_cases k : ∃ x : Lattice N, fineSite x = y
    · obtain ⟨x,rfl⟩ := k
      rw [first,fermionLinks]
      group
    exact remaining _ _ _ _ k
  have s : Continuous fun u => w.density (insert V u)*h (insert V u) :=
    (w.continuous.mul a).comp (insert_continuous.comp (continuous_const.prodMk continuous_id))
  exact integral_pos_of_integrable_nonneg_nonzero (x:=U) s
    (s.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (fun _ => mul_nonneg (w.nonneg _) (q _)) (by rw [e]; exact (mul_pos p r).ne')

/-- A continuous, gauge-invariant mark supported on a large plaquette. -/
def mark (x : Lattice N) (i j : Fin 4) (δ : ℝ) (U : GaugeField (N*2)) : ℝ :=
  max 0 (size (plaquette U (fineSite x) i j)-δ)

variable (x : Lattice N) (i j : Fin 4) (δ : ℝ)
lemma mark_continuous : Continuous (mark x i j δ) :=
  continuous_const.max (((continuous_subtype_val.comp (plaquette_continuous _ _ _)).sub
    continuous_const).norm.sub continuous_const)

lemma mark_gauge (t : Lattice (N*2) → SU2) (U : GaugeField (N*2)) :
    mark x i j δ (gaugeTransform t U)=mark x i j δ U := by
  rw [mark,mark,plaquette_gauge,size_conj]

open FlatMode in
theorem mark_positive (cut : Lattice N) (β : ℝ) {c : SU2 → ℝ} (hc : IsCutoff c)
    (ij : i≠j) {g : SU2} (p : 0 < c g) (d : δ < size g) :
    0 < marked (wilsonFamily N β hc) (mark x i j δ) (links cut) := by
  apply marked_positive _ _ (mark_continuous _ _ _ _) (fun _ => le_max_left _ _) _
    ((unchanged (links (fineSite cut)) x ij g).trans (lift cut))
    (allowed (flat (fineSite cut)) β hc _ p)
  rw [mark,changed (flat (fineSite cut)) x ij]
  exact lt_max_of_lt_right (sub_pos.mpr d)

end
end Paper.Retained
