import ChargeLimit.BornModulus

/-! Comparison of two possibly different microscopic realizations.
Only the limiting ordered two- and three-point tables need agree.
Their probability spaces and Hilbert spaces need not be identified. -/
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

theorem Observed.proportional (h : Observed D M z y w) (g : Observed E N u v t)
    (he : Agrees D E 2) (hh : Agrees D E 3) {p : ℂ}
    (hz : u = p * z) (hy : v = p * y) : t = p * w := by
  obtain ⟨α,n,f,hf,hp⟩ := h.positive
  have hn := h.second.compare g.second he (norm_length α (supported.compact hf))
  have ha := h.third.compare g.third hh (action_length u v α n (supported.compact hf))
  rw [g.action α hf,← hn,hz,hy,action_scale_eq,map_smul,smul_eq_mul,h.action α hf,← mul_assoc] at ha
  exact (mul_right_cancel₀ hp ha).symm

theorem Observed.phase (h : Observed D M z y w) (g : Observed E N u v t)
    (he : Agrees D E 2) (hh : Agrees D E 3) (hq : Witness D q) (hw : w ≠ 0) :
    ∃! p : ℂ, ‖p‖ = 1 ∧ u = p * z ∧ v = p * y ∧ t = p * w := by
  obtain ⟨hz,hy⟩ := h.ratio hq
  let p := u / z
  have hu : u = p * z := (div_mul_cancel₀ _ hz).symm
  have hv : v = p * y := by rw [(h.parallel g he hq).2,hy,hu,mul_assoc]
  have ht := h.proportional g he hh hu hv
  have hm := h.modulus g he
  rw [ht,norm_mul] at hm
  have h1 : ‖p‖ = 1 := mul_right_cancel₀ (norm_ne_zero_iff.mpr hw)
    (hm.symm.trans (one_mul _).symm)
  refine ⟨p,⟨h1,hu,hv,ht⟩,?_⟩
  exact fun _ hp => mul_right_cancel₀ hz (hp.2.1.symm.trans hu)

theorem identified (h : ChargedLaw L z y w Interacting) (g : ChargedLaw K u v t Interacting)
    (he : Agrees L.table K.table 2) (hh : Agrees L.table K.table 3)
    (hq : Witness L.table q) :
    ∃! p : ℂ, ‖p‖ = 1 ∧ u = p * z ∧ v = p * y ∧ t = p * w := by
  obtain ⟨M,hm⟩ := observe h
  obtain ⟨N,hn⟩ := observe g
  exact hm.phase hn he hh hq (law_nonzero h)

end ChargeLimit.Born
