import ChargeLimit.HeatTransport

/-! For a compact frequency input, compensate the damping at the
chosen positive height. The result is independent of that height. -/
noncomputable section
open Paper Complex Set Filter MeasureTheory
open scoped Topology SchwartzMap
namespace ChargeLimit.Heat
open Ordered Tubes
variable {k : ℕ} {H : ComplexPoints k → ℂ} {N : ℕ} {C t : ℝ}
  {φ g : 𝓢(Bundle k,ℂ)}

def initial (H : ComplexPoints k → ℂ) (hφ : HasCompactSupport (⇑φ)) :=
  slice H (vertical k 1) (phase hφ (-vertical k 1))

lemma Bound.initial_eq (h : Bound H N C) (hφ : HasCompactSupport (⇑φ)) (ht : 0 < t) :
    initial H hφ = slice H (vertical k t) (phase hφ (-vertical k t)) := by
  have hv : vertical k 1 = vertical k t + I • realAxis (imaginary (vertical k (1-t))) := by
    rw [← vertical_imaginary,← vertical_sub,add_sub_cancel]
  have ha : vertical k t + I • realAxis (imaginary (vertical k (1-t))) ∈ tube k :=
    hv ▸ vertical_tube k one_pos
  have he := h.transport (vertical_tube k ht) _ ha (phase_compact hφ (-vertical k 1))
  rw [← hv,phase_add,← vertical_imaginary,← vertical_sub,
    show -vertical k 1 + (vertical k 1 - vertical k t) = -vertical k t by abel] at he
  exact he

def masked (hg : HasCompactSupport (⇑g)) := phase hg (-vertical k 1)

lemma masked_apply (hg : HasCompactSupport (⇑g)) (t : ℝ) (ξ : Bundle k) :
    masked hg (t • ξ) = g (t • ξ) * exp (exponent k (-vertical k t) ξ) := by
  rw [masked,phase_apply,map_neg,map_neg,neg_apply,neg_apply,edgeLine_smul k t,smul_apply,
    (exponent k (vertical k 1)).map_smul]
  rfl

lemma masked_radial (hg : HasCompactSupport (⇑g)) (φ : 𝓢(Bundle k,ℂ)) (ht : 0 < t) :
    phase (radial_compact hg φ ht.ne') (-vertical k t) = radial (masked hg) φ t := by
  ext ξ
  rw [phase_apply,radial_apply,radial_apply,masked_apply]
  exact mul_right_comm _ _ _

lemma Bound.masked (h : Bound H N C) (hg : HasCompactSupport (⇑g))
    (φ : 𝓢(Bundle k,ℂ)) (ht : 0 < t) :
    initial H (radial_compact hg φ ht.ne') = slice H (vertical k t) (radial (masked hg) φ t) := by
  rw [h.initial_eq _ ht,masked_radial hg φ ht]

end ChargeLimit.Heat
