import ChargeLimit.TubeConvex
import ChargeLimit.EdgePairing

/-! A power bound on heat-separated configurations. A configuration
has margin d if removing the standard imaginary displacement of size d
still leaves a point of the open tube. This is uniform in the real
coordinates and imposes no boundary distribution hypothesis. -/
noncomputable section
open Paper Complex Filter Set
open scoped Topology InnerProductSpace
namespace ChargeLimit.Heat
open Ordered Tubes
variable {k : ℕ} {z w : ComplexPoints k}

def realAxis (x : Bundle k) : ComplexPoints k := fun j μ => (x j μ:ℂ)

lemma real_add (x y : Bundle k) : realAxis (x+y) = realAxis x + realAxis y := by
  funext j μ
  simp [realAxis]

lemma real_scale (t : ℝ) (x : Bundle k) : realAxis (t • x) = (t:ℂ) • realAxis x := by
  funext j μ
  simp [realAxis]

lemma real_continuous (k : ℕ) : Continuous (realAxis (k:=k)) := by
  unfold realAxis
  fun_prop

lemma forward_real (x : Bundle k) : forward (realAxis x) := by
  intro i j _
  have h : imaginary (realAxis x) = 0 := by ext; simp [imaginary,realAxis]
  simp [h,weakFuture,lorentzForm]

lemma add_real (hz : z ∈ tube k) (x : Bundle k) : z + realAxis x ∈ tube k :=
  add_forward hz (forward_real x)

lemma shift_eq (t : ℝ) (x : Bundle k) :
    shifted t x.ofLp = vertical k t + realAxis x := by
  funext i μ
  simp [vertical,shifted,realAxis,sub_eq_add_neg,add_comm]

lemma vertical_sub (k : ℕ) (s t : ℝ) :
    vertical k s - vertical k t = vertical k (s-t) := by
  rw [vertical_smul k s,vertical_smul k t,← sub_smul,← ofReal_sub,← vertical_smul]

lemma vertical_zero (k : ℕ) : vertical k 0 = 0 := by rw [vertical_smul,ofReal_zero,zero_smul]

lemma real_exponent (x ξ : Bundle k) :
    exponent k (realAxis x) ξ = ((2*Real.pi * ⟪ξ,x⟫_ℝ : ℝ) : ℂ) * I := by
  have he := exponent_shift 0 x ξ
  rwa [shift_eq,vertical_zero,zero_add,map_zero,zero_apply,zero_add] at he

lemma vertical_imaginary (k : ℕ) (s : ℝ) :
    vertical k s = I • realAxis (imaginary (vertical k s)) := by
  funext i μ
  apply Complex.ext <;> by_cases he : μ = 3 <;>
    simp [vertical,shifted,realAxis,imaginary,he]

structure Bound (H : ComplexPoints k → ℂ) (N : ℕ) (C : ℝ) : Prop where
  nonneg : 0 ≤ C
  analytic : DifferentiableOn ℂ H (tube k)
  estimate : ∀ d : ℝ, 0 < d → d ≤ 1 → ∀ z, z - vertical k d ∈ tube k →
    ‖H z‖ ≤ C * (d⁻¹)^N

variable {H : ComplexPoints k → ℂ} {N : ℕ} {C : ℝ} (h : Bound H N C)
include h

theorem Bound.local_bound (hz : z ∈ tube k) :
    ∃ B : ℝ, ∀ᶠ u in 𝓝 z, ∀ v, forward v → ‖H (u+v)‖ ≤ B := by
  have hc : Continuous (fun d : ℝ => z - vertical k d) :=
    ((continuous_const (y:=z)).sub (continuous_ofReal.smul (continuous_const (y:=vertical k 1)))).congr
      fun d => by rw [vertical_smul k d]; rfl
  have he := hc.continuousAt (x:=0)
  have ht : ∀ᶠ d : ℝ in 𝓝 0, z - vertical k d ∈ tube k :=
    he.eventually ((tube_open k).eventually_mem (by simpa [vertical_zero] using hz))
  have hp : ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d := self_mem_nhdsWithin
  obtain ⟨d,hd,h1,hu⟩ := (hp.and
    (nhdsWithin_le_nhds ((ge_mem_nhds zero_lt_one).and ht))).exists
  refine ⟨C * (d⁻¹)^N,?_⟩
  have hl : Continuous (fun u : ComplexPoints k => u - vertical k d) :=
    continuous_id.sub continuous_const
  filter_upwards [hl.continuousAt.eventually ((tube_open k).eventually_mem hu)] with u h' v hv
  apply h.estimate d hd h1
  rw [add_sub_right_comm]
  exact add_forward h' hv

lemma Bound.uniform (hz : z ∈ tube k) : ∃ B : ℝ, ∀ x, ‖H (z + realAxis x)‖ ≤ B := by
  obtain ⟨B,hB⟩ := h.local_bound hz
  exact ⟨B,fun x => hB.self_of_nhds _ (forward_real x)⟩

lemma Bound.ray {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (x : Bundle k) :
    ‖H (vertical k t + realAxis x)‖ ≤ C * (t / 2)⁻¹ ^ N := by
  apply h.estimate _ (half_pos ht) ((half_le_self ht.le).trans ht')
  rw [add_sub_right_comm,vertical_sub]
  exact add_real (vertical_tube k (sub_pos.mpr (half_lt_self ht))) _

end ChargeLimit.Heat
