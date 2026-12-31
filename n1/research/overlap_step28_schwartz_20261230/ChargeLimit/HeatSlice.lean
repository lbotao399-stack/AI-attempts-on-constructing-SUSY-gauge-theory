import ChargeLimit.HeatControl
import ChargeLimit.DiskIntegral

/-! Every slice through the tube is a tempered distribution of
order zero in position space. Its Fourier pairing is holomorphic
on each complex line with a real direction. -/
noncomputable section
open Paper Filter Set Complex FourierTransform MeasureTheory Metric
open scoped Topology SchwartzMap FourierTransform
namespace ChargeLimit.Heat
open Ordered Tubes
variable {k : ℕ} {z : ComplexPoints k} {H : ComplexPoints k → ℂ} {N : ℕ} {C : ℝ}

def smear (H : ComplexPoints k → ℂ) (z : ComplexPoints k) (f : 𝓢(Bundle k,ℂ)) :=
  ∫ x, f x * H (z + realAxis x)

def slice (H : ComplexPoints k → ℂ) (z : ComplexPoints k) (φ : 𝓢(Bundle k,ℂ)) :=
  smear H z (𝓕 φ)

variable (h : Bound H N C)
include h

lemma Bound.integrable (hz : z ∈ tube k) (f : 𝓢(Bundle k,ℂ)) :
    Integrable fun x => f x * H (z + realAxis x) := by
  obtain ⟨B,hB⟩ := h.uniform hz
  have hc : Continuous fun x => H (z + realAxis x) :=
    h.analytic.continuousOn.comp_continuous (continuous_const.add (real_continuous k))
      (add_real hz)
  refine (f.integrable.norm.mul_const B).mono' (f.continuous.mul hc).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hB x) (norm_nonneg _)

lemma Bound.norm_smear (hz : z ∈ tube k) (f : 𝓢(Bundle k,ℂ))
    {B : ℝ} (hb : ∀ x, ‖H (z + realAxis x)‖ ≤ B) :
    ‖smear H z f‖ ≤ B * ‖f.toLp 1 volume‖ := by
  rw [smear,SchwartzMap.norm_toLp_one,mul_comm,← integral_mul_const]
  refine (norm_integral_le_integral_norm _).trans (integral_mono (h.integrable hz f).norm
    (f.integrable.norm.mul_const B) fun x => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _)

def Bound.position (h : Bound H N C) (hz : z ∈ tube k) : Functional k :=
  SchwartzMap.mkCLMtoNormedSpace (smear H z) (by
    intro f g
    simp only [smear,add_apply,add_mul]
    exact integral_add (h.integrable hz f) (h.integrable hz g)) (by
    intro a f
    simp only [smear,smul_apply,RingHom.id_apply,smul_eq_mul,mul_assoc,integral_const_mul]) (by
    obtain ⟨B,hB⟩ := h.uniform hz
    have hb := (norm_nonneg _).trans (hB 0)
    obtain ⟨m,M,hM,he⟩ := SchwartzMap.norm_toLp_le_seminorm ℂ ℂ 1 (volume : Measure (Bundle k))
    refine ⟨Finset.Iic (m,0),B*M,mul_nonneg hb hM,fun f => ?_⟩
    rw [mul_assoc]
    exact (h.norm_smear hz f hB).trans (mul_le_mul_of_nonneg_left (he f) hb))

def Bound.frequency (h : Bound H N C) (hz : z ∈ tube k) : Functional k :=
  (h.position hz).comp (fourierCLM ℂ 𝓢(Bundle k,ℂ))

lemma Bound.frequency_apply (hz : z ∈ tube k) (φ : 𝓢(Bundle k,ℂ)) :
    h.frequency hz φ = slice H z φ := rfl

lemma Bound.holomorphic {U : Set ℂ} (ho : IsOpen U) {Z : ℂ → ComplexPoints k}
    (hd : Differentiable ℂ Z) (hz : MapsTo Z U (tube k)) (φ : 𝓢(Bundle k,ℂ)) :
    DifferentiableOn ℂ (fun s => slice H (Z s) φ) U := by
  let f := 𝓕 φ
  let G (s : ℂ) (x : Bundle k) := f x * H (Z s + realAxis x)
  refine integral_on_open (G:=G) ho (fun s hs => h.integrable (hz hs) f) ?_ ?_
  · exact Eventually.of_forall fun x => (h.analytic.comp
      (hd.add_const (realAxis x)).differentiableOn fun s hs => add_real (hz hs) x).const_mul _
  intro s hs
  obtain ⟨B,hb⟩ := h.local_bound (hz hs)
  obtain ⟨r,hr,hu⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((ho.eventually_mem hs).and ((hd.continuous.tendsto s).eventually hb))
  refine ⟨r,fun x => ‖f x‖ * B,hr,fun _ hx => (hu hx).1,f.integrable.norm.mul_const _,
    Eventually.of_forall fun x t ht => ?_⟩
  dsimp only [G]
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left ((hu ht).2 _ (forward_real x)) (norm_nonneg _)

end ChargeLimit.Heat
