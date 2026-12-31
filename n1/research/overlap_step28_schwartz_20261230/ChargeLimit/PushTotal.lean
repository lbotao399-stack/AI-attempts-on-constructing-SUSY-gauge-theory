import ChargeLimit.PushMean

/-! The conditional mark is tame and integrates to the original coefficient
at every finite cut. The redundant fiber coordinates have Haar mass one. -/

noncomputable section
open Paper MeasureTheory Filter Set Module
open scoped Topology
namespace ChargeLimit.Push
open Equation
variable {N : ℕ+} {r : Bool} {e : Edge N} {a : Fin 3}

variable {D E : Type*} [AddCommGroup D] [Module ℂ D] [Module.Finite ℂ D]
  [AddCommGroup E] [Module ℂ E] [Module.Finite ℂ E]
variable {F G : GaugeField (N*2) → D}

theorem mean_tame (hf : Tame F) : Tame (mean F) := by
  intro φ
  obtain ⟨m,C,hC⟩ := hf φ
  simp only [mean_coeff hf false]
  constructor
  · have h := (m.comp (fill_law false N).measurable).stronglyMeasurable
    exact (h.integral_prod_left' (μ:=gaugeMeasure (N*2))).measurable
  refine ⟨C,fun V => ?_⟩
  have k : ∀ᵐ H ∂gaugeMeasure (N*2), ‖φ (F (fill false H V))‖ ≤ C := Eventually.of_forall fun _ => hC _
  simpa using norm_integral_le_of_norm_le_const k

theorem total_coeff (hf : Tame F) (φ : D →ₗ[ℂ] ℂ) :
    (∫ V, φ (mean F V) ∂gaugeMeasure N) =
      ∫ U, φ (F U) ∂gaugeMeasure (N*2) := by
  simp only [mean_coeff hf false]
  let T := fun p : GaugeField (N*2) × GaugeField N => fill false p.1 p.2
  let μ := (gaugeMeasure (N*2)).prod (gaugeMeasure N)
  have ht : MeasurePreserving T μ (gaugeMeasure (N*2)) := fill_law false N
  have hi := integrable_coeff hf φ
  have hm : AEStronglyMeasurable (fun U => φ (F U)) (μ.map T) :=
    ht.map_eq.symm ▸ hi.aestronglyMeasurable
  symm
  calc
    _ = ∫ U, φ (F U) ∂μ.map T := by rw [ht.map_eq]
    _ = ∫ p, φ (F (T p)) ∂μ := integral_map ht.measurable.aemeasurable hm
    _ = _ := integral_prod_symm _ (ht.integrable_comp_of_integrable hi)

theorem total (hf : Tame F) : sumHaar (mean F) = sumHaar F := by
  refine test_ext fun φ => ?_
  rw [coeff (mean_tame hf),coeff hf,total_coeff hf]

end ChargeLimit.Push
