import ChargeLimit.BornExtraction
import ChargeLimit.BornIdentify

/-! The actual scalar formula. Three finite linear readings, besides
the common reference ratio, determine the phase-fixed coefficients.
The division lemmas are restricted to a nonzero measured response. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped SchwartzMap Topology InnerProductSpace
namespace ChargeLimit.Born
open Ordered Physical FromTarget
variable {R : QuantumTheory} {f : Test} {α : Fin 2} {n : ℕ}
variable {z y w u v t : ℂ}
open Physical.Moment
variable {A B : Moment.Family} {m : ℕ} {M N : Moment.Functional}
variable {D E : Data} {L K : Regulators}
variable {q : 𝓢(Points 2,ℂ)}

def weight2 (D : Data) (α : Fin 2) (hf : f ∈ supported n) :=
  extract (norm_length α (supported.compact hf)) D

def energy2 (D : Data) (α : Fin 2) (hf : f ∈ supported n) :=
  extract (derivative_length α (supported.compact hf)) D

def current3 (D : Data) (q : 𝓢(Points 2,ℂ)) (α : Fin 2) (hf : f ∈ supported n) :=
  extract (action_length 1 (ratio D q) α n (supported.compact hf)) D

def magnitude (D : Data) (α : Fin 2) (hf : f ∈ supported n) :=
  Real.sqrt (energy2 D α hf / weight2 D α hf).re

def leading (D : Data) (q : 𝓢(Points 2,ℂ)) (α : Fin 2) (hf : f ∈ supported n) :=
  (magnitude D α hf:ℂ) * weight2 D α hf / current3 D q α hf

theorem Observed.signal (h : Observed D M z y w) :
    ∃ (α : Fin 2) (n : ℕ) (f : Test) (hf : f ∈ supported n), weight2 D α hf ≠ 0 := by
  obtain ⟨α,n,f,hf,hp⟩ := h.positive
  exact ⟨α,n,f,hf,by rwa [weight2,extract_eq _ h.second]⟩

theorem Observed.magnitude (h : Observed D M z y w) {hf : f ∈ supported n}
    (hp : weight2 D α hf ≠ 0) : Born.magnitude D α hf = ‖w‖ := by
  have he : energy2 D α hf = (‖w‖:ℂ)^2 * weight2 D α hf := by
    rw [energy2,weight2,extract_eq _ h.second,extract_eq _ h.second,h.energy]
  rw [Born.magnitude,he,mul_div_cancel_right₀ _ hp,← Complex.ofReal_pow,Complex.ofReal_re,
    Real.sqrt_sq (norm_nonneg _)]

theorem Observed.relation (h : Observed D M z y w) (hq : Witness D q)
    (α : Fin 2) (hf : f ∈ supported n) :
    z * current3 D q α hf = w * weight2 D α hf := by
  rw [current3,weight2,extract_eq _ h.third,extract_eq _ h.second,← h.action α hf]
  have hy := (h.ratio hq).2
  have he := action_scale_eq z 1 (Born.ratio D q) α n (supported.compact hf)
  rw [mul_one] at he
  rw [hy,he,map_smul,smul_eq_mul]

end ChargeLimit.Born
