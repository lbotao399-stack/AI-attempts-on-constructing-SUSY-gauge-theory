import Paper.MarkIntegral
import Paper.Unbounded

/-! # A large plaquette and four target fields

The strict failure of the fixed-background vacuum comparison has
positive Haar measure in every neighborhood of a flat field. It
persists where the vacuum is nonzero and with the actual indicator
in the numerator. No claim about the fully integrated bound follows. -/

namespace Paper.Retained
open MeasureTheory
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {N : ℕ+} (x : Lattice N) (i j : Fin 4) (δ : ℝ)

/-- A specified fine plaquette fails the small-field test. -/
def large (U : GaugeField (N*2)) : ℝ :=
  if δ ≤ size (plaquette U (fineSite x) i j) then 1 else 0

lemma large_measurable : Measurable (large x i j δ) := by
  have k : Continuous fun U : GaugeField (N*2) => size (plaquette U (fineSite x) i j) :=
    ((continuous_subtype_val.comp (plaquette_continuous _ _ _)).sub continuous_const).norm
  exact Measurable.ite (isClosed_le continuous_const k).measurableSet
    measurable_const measurable_const

lemma large_tame (X : Grassmann N) :
    Tame (fun U => (large x i j δ U : ℂ) • X) := by
  intro φ
  simp only [map_smul,smul_eq_mul]
  refine ⟨(Complex.continuous_ofReal.measurable.comp (large_measurable _ _ _ _)).mul
    measurable_const, ‖φ X‖, fun U => ?_⟩
  unfold large
  split <;> simp

lemma mark_le_large {β : ℝ} {c : SU2 → ℝ} (hc : IsCutoff c)
    (ij : i ≠ j) (d : 0 ≤ δ) (V : GaugeField N) :
    marked (wilsonFamily N β hc) (mark x i j δ) V ≤
      marked (wilsonFamily N β hc) (large x i j δ) V := by
  let w := wilsonFamily N β hc
  have a : Continuous (insert V) := insert_continuous.comp (continuous_const.prodMk continuous_id)
  apply integral_mono
  · exact ((slice w V).mul ((mark_continuous x i j δ).comp a)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  · refine ((slice w V).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).mul_bdd
      (c:=1) ((large_measurable _ _ _ _).comp a.measurable).aestronglyMeasurable
      (ae_of_all _ fun U => ?_)
    dsimp only [large,Function.comp_apply]
    split <;> simp
  intro U
  change w.density (insert V U) * _ ≤ w.density (insert V U) * _
  by_cases h : w.density (insert V U)=0
  · simp [h]
  apply mul_le_mul_of_nonneg_left _ (w.nonneg _)
  have b := wilson_small (β:=β) (U:=insert V U) hc h (fineSite x) i j ij
  unfold large mark
  split
  · exact max_le zero_le_one (by linarith)
  exact max_le le_rfl (by linarith)

end
end Paper.Retained

namespace Paper.FlatMode
open Retained MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator Topology
noncomputable section
variable {N : ℕ+} (cut x : Lattice N)

/-- Arbitrary positions of the four bilinears, arbitrary finite C,
and any threshold below a radius at which the cutoff is positive. -/
theorem marked_failure (i j : Fin 4) (ij : i ≠ j)
    (β : ℝ) {c : SU2 → ℝ} (hc : IsCutoff c)
    (δ : ℝ) (d : 0 ≤ δ) {g : SU2} (p : 0 < c g) (m : δ < size g)
    (y z t u : Lattice N) (C : ℝ) {S : Set (GaugeField N)} (s : S ∈ 𝓝 (links cut)) :
    let w := wilsonFamily N β hc
    let F := fun U : GaugeField (N*2) => (large x i j δ U : ℂ) •
      (latticeField y U (.bilinear true) * latticeField z U (.bilinear true) *
        (latticeField t U (.bilinear false) * latticeField u U (.bilinear false)))
    Tame F ∧ 0 < gaugeMeasure N {V | V ∈ S ∧ 0 < density w V ∧
      berezinOn (gaussianOn (onSpin chargeConj * overlap cut V)) ≠ 0 ∧
      C * density w V * ‖berezinOn (gaussianOn (onSpin chargeConj * overlap cut V))‖ <
        ‖berezinOn (gaussianOn (onSpin chargeConj * overlap cut V) * source w F V)‖} := by
  intro w F
  let U := trivialField (N*2)
  let X := latticeField y U (.bilinear true) * latticeField z U (.bilinear true) *
    (latticeField t U (.bilinear false) * latticeField u U (.bilinear false))
  have e : F = fun U => (large x i j δ U : ℂ) • X := by rfl
  rw [e]
  refine ⟨large_tame _ _ _ _ _,?_⟩
  have a := unbounded cut w (positive cut β hc) X (four cut x U y z t u).2
    (marked w (mark x i j δ)) (marked_continuous _ _ (mark_continuous _ _ _ _)).continuousAt
    (mark_positive _ _ _ _ cut β hc ij p m) C s
  refine lt_of_lt_of_le a (measure_mono ?_)
  rintro V ⟨hV,b,n,k⟩
  refine ⟨hV,b,n,lt_of_lt_of_le k ?_⟩
  have q := mark_le_large x i j δ (β:=β) hc ij d V
  have r := (marked_nonneg w (mark x i j δ) (fun _ => le_max_left _ _) V).trans q
  rw [scalar,mul_smul_comm,map_smul,smul_eq_mul,norm_mul,Complex.norm_of_nonneg r]
  exact mul_le_mul_of_nonneg_right q (norm_nonneg _)

end
end Paper.FlatMode
