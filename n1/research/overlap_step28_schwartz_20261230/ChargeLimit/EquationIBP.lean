import ChargeLimit.EquationJet

/-! Integration by parts separately for each oriented generator and
for every polynomial coefficient. The force has its actual action sign. -/

noncomputable section
open Paper Matrix MeasureTheory Complex
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Equation
variable {N : ℕ+} {r : Bool} {x : Lattice N} {i : Fin 4} {a : Fin 3}

variable (r : Bool) (cut : Lattice N) (w : Weight N) (e : Edge N) (a : Fin 3)
variable {O : GaugeField (N*2) → Grassmann N}

variable {w} (hw : Smooth fun U => (w.density U : ℂ))

lemma integrable_coeff {V : Type*} [AddCommGroup V] [Module ℂ V]
    {F : GaugeField N → V} (hf : Tame F) (φ : V →ₗ[ℂ] ℂ) :
    Integrable (fun U => φ (F U)) (gaugeMeasure N) := by
  obtain ⟨m,C,hC⟩ := hf φ
  exact Integrable.of_bound m.aestronglyMeasurable C (ae_of_all _ hC)

include hw in
theorem coefficient (h : Smooth O) (φ : Grassmann N →ₗ[ℂ] ℂ) :
    ∫ U, φ (raw cut w (markDiff r e a O) U) ∂gaugeMeasure (N*2) =
      -∫ U, φ (loaded r cut w e a O U) ∂gaugeMeasure (N*2) := by
  have d := haar_slope r (spot r e) a ((raw_tame cut w h.tame).map φ)
    ((jet_tame r cut e a hw h).map φ) (fun U => raw_slope r cut e a hw h U φ)
  simp only [jet,map_add] at d
  rw [integral_add (integrable_coeff (raw_tame cut w (show Tame (markDiff r e a O) from diff_tame h _ _ _)) φ)
    (integrable_coeff (loaded_tame r cut e a hw h.tame) φ)] at d
  exact eq_neg_of_add_eq_zero_left d

include hw in
theorem links (h : Smooth O) :
    Integrable (integrand cut w (markDiff r e a O)) (gaugeMeasure (N*2)) ∧
    Integrable (integrand cut w (fun U => O U * -force r cut w e a U)) (gaugeMeasure (N*2)) ∧
    ∫ U, integrand cut w (markDiff r e a O) U ∂gaugeMeasure (N*2) =
      ∫ U, integrand cut w (fun U => O U * -force r cut w e a U) U ∂gaugeMeasure (N*2) := by
  have he : integrand cut w (fun U => O U * -force r cut w e a U) =
      fun U => -berezinOn (loaded r cut w e a O U) := by
    funext U
    simp only [loaded,read_raw,integrand,mul_neg,map_neg]
  rw [he,integral_neg]
  refine ⟨integrand_integrable cut w (diff_tame h _ _ _),
    (integrable_coeff (loaded_tame r cut e a hw h.tame) berezinOn).neg,?_⟩
  simpa only [read_raw] using coefficient r cut e a hw h berezinOn

end ChargeLimit.Equation
