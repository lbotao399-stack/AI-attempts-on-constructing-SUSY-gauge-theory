import LocalBounds.ConeSample
import Mathlib.Probability.Kernel.Disintegration.Integral
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# A single Hilbert target for the conditional four-column amplitudes

Condition on the actual momentum only after moving the measured column
to a standard Borel target. Put each conditional L² in its own orthogonal
summand. The only measurability required of the resulting vector fields is
that of the scalar quadratic forms, proved via the conditional kernel.
-/
noncomputable section
open MeasureTheory Filter Set Topology Classical
open scoped InnerProductSpace ENNReal
namespace XuGap
open Compose Spectral
set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 5400

open ProbabilityTheory
variable (ρ : Measure (Light × Column4)) [IsFiniteMeasure ρ]

abbrev Compose.ConeSpace := lp (fun p : Light => Lp ℂ 2 (ρ.condKernel p)) 2

def Compose.summand {ι : Type*} [DecidableEq ι] (K : ι → Type*)
    [∀ i, NormedAddCommGroup (K i)] [∀ i, InnerProductSpace ℂ (K i)] (i : ι) :
    K i →ₗᵢ[ℂ] lp K 2 where
  toLinearMap := lp.lsingle 2 i
  norm_map' x := by
    change ‖lp.single (E := K) 2 i x‖ = ‖x‖
    exact lp.norm_single (E := K) (p := 2) (by norm_num) i x

def Compose.fibreInjection (p : Light) :
    Lp ℂ 2 (ρ.condKernel p) →ₗᵢ[ℂ] ConeSpace ρ :=
  summand (fun q : Light => Lp ℂ 2 (ρ.condKernel q)) p

theorem Compose.restore_mem (d : ℕ → ℝ) (p : Light) (i : Fin 4) :
    MemLp (fun z => restore d p z i) 2 (ρ.condKernel p) := by
  have hm : Measurable (restore d p) :=
    (measurable_const (a := (d (bandLabel p.val))⁻¹)).smul clip_column_measurable
  have h : Measurable (fun z => restore d p z i) := (measurable_pi_apply i).comp hm
  apply MemLp.of_bound h.aestronglyMeasurable ‖(d (bandLabel p.val))⁻¹‖
  filter_upwards with z
  refine (norm_le_pi_norm (restore d p z) i).trans ?_
  rw [restore,norm_smul]
  exact mul_le_of_le_one_right (norm_nonneg _) (clip_column_bound z)

def Compose.fibreCoordinate (d : ℕ → ℝ) (p : Light) (i : Fin 4) :
    Lp ℂ 2 (ρ.condKernel p) :=
  (restore_mem ρ d p i).toLp _

def Compose.fibreBasis (d : ℕ → ℝ) (p : Light) (i : Fin 4) : ConeSpace ρ :=
  fibreInjection ρ p (fibreCoordinate ρ d p i)

def Compose.response {B : Type*} [AddCommGroup B] [Module ℂ B] (w : Column4)
    (y : Fin 4 → B) : B := ∑ i, w i • y i

theorem Compose.coordinate_response (d : ℕ → ℝ) (p : Light) (w : Column4) :
    ∀ᵐ z ∂ρ.condKernel p, response w (fibreCoordinate ρ d p) z = linearTest w (restore d p z) := by
  have coord (i : Fin 4) : ∀ᵐ z ∂ρ.condKernel p,
      (w i • fibreCoordinate ρ d p i : Lp ℂ 2 (ρ.condKernel p)) z = w i * restore d p z i := by
    filter_upwards [Lp.coeFn_smul (w i) (fibreCoordinate ρ d p i),
      (restore_mem ρ d p i).coeFn_toLp] with z hz he
    change fibreCoordinate ρ d p i z = _ at he
    rw [hz,Pi.smul_apply,he,smul_eq_mul]
  let f (i : Fin 4) := w i • fibreCoordinate ρ d p i
  have sum : ∀ᵐ z ∂ρ.condKernel p,
      (∑ i, f i : Lp ℂ 2 (ρ.condKernel p)) z = ∑ i, f i z :=
    lp_sum (ContinuousLinearMap.id ℂ _) f Finset.univ
  filter_upwards [sum,ae_all_iff.mpr coord] with z hs hc
  exact hs.trans (Finset.sum_congr rfl fun i _ => hc i)

theorem Compose.fibre_response (d : ℕ → ℝ) (p : Light) (w : Column4) :
    ENNReal.ofReal (‖response w (fibreBasis ρ d p)‖^2) =
      ∫⁻ z, ENNReal.ofReal (‖linearTest w (restore d p z)‖^2) ∂ρ.condKernel p := by
  have eq : response w (fibreBasis ρ d p) =
      fibreInjection ρ p (response w (fibreCoordinate ρ d p)) := by
    simp only [response,fibreBasis,map_sum,map_smul]
  rw [eq,LinearIsometry.norm_map,fibre_norm]
  apply lintegral_congr_ae
  filter_upwards [coordinate_response ρ d p w] with z h
  rw [h]

theorem Compose.fibre_response_measurable (d : ℕ → ℝ) {A : Type*} [MeasurableSpace A]
    {p : A → Light} (hp : Measurable p) {w : A → Column4} (hw : Measurable w) :
    Measurable (fun x => ‖response (w x) (fibreBasis ρ d (p x))‖^2) := by
  let f (y : A × Column4) := ENNReal.ofReal
    (‖linearTest (w y.1) (restore d (p y.1) y.2)‖^2)
  have mf : Measurable f :=
    ((linear_test_measurable (hw.comp measurable_fst)
      ((restore_measurable d).comp ((hp.comp measurable_fst).prodMk measurable_snd))).norm.pow_const
        2).ennreal_ofReal
  have m := mf.lintegral_kernel_prod_right' (κ := ρ.condKernel.comap p hp)
  have e : (fun x => ‖response (w x) (fibreBasis ρ d (p x))‖^2) =
      fun x => (∫⁻ z, f (x,z) ∂(ρ.condKernel.comap p hp) x).toReal := by
    funext x
    rw [Kernel.comap_apply]
    exact (ENNReal.toReal_ofReal (sq_nonneg _)).symm.trans
      (congrArg ENNReal.toReal (fibre_response ρ d (p x) (w x)))
  rw [e]
  exact m.ennreal_toReal

theorem Compose.fibre_integral (d : ℕ → ℝ) {w : Light → Column4} (hw : Measurable w) :
    (∫⁻ p, ENNReal.ofReal (‖response (w p) (fibreBasis ρ d p)‖^2) ∂ρ.fst) =
      ∫⁻ y, sampleCost d w y ∂ρ := by
  rw [← Measure.lintegral_condKernel (sample_cost_measurable d hw)]
  exact lintegral_congr fun p => fibre_response ρ d p (w p)

#print axioms XuGap.Compose.restore_mem
#print axioms XuGap.Compose.coordinate_response
#print axioms XuGap.Compose.fibre_response
#print axioms XuGap.Compose.fibre_response_measurable
#print axioms XuGap.Compose.fibre_integral
end XuGap
