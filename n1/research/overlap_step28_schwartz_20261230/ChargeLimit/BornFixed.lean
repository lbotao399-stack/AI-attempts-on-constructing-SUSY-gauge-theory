import ChargeLimit.BornNormal

/-! Equality of the phase-fixed coefficients for any two charged
laws realizing the same ordered data at orders two and three.
The two probability spaces may be unrelated. -/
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

theorem unique_positive {a b : ℝ} (h : ChargedLaw L z y (a:ℂ) Interacting)
    (g : ChargedLaw K u v (b:ℂ) Interacting)
    (ha : 0 < a) (hb : 0 < b) (he : Agrees L.table K.table 2)
    (hh : Agrees L.table K.table 3) (hq : Witness L.table q) :
    u = z ∧ v = y ∧ b = a := by
  obtain ⟨p,⟨hp,hu,hv,hw⟩,_⟩ := identified h g he hh hq
  have hm := congrArg norm hw
  rw [norm_mul,hp,one_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_of_pos ha,abs_of_pos hb] at hm
  subst b
  have h1 : p = 1 := mul_right_cancel₀ (law_nonzero h) (hw.symm.trans (one_mul _).symm)
  exact ⟨by rwa [h1,one_mul] at hu,by rwa [h1,one_mul] at hv,rfl⟩

theorem calibrated (h : ChargedLaw L z y w Interacting) (hq : Witness L.table q) :
    ∃ (α : Fin 2) (n : ℕ) (f : Test) (hf : f ∈ supported n),
      weight2 L.table α hf ≠ 0 ∧ 0 < magnitude L.table α hf ∧
      current3 L.table q α hf ≠ 0 ∧
      ChargedLaw L (leading L.table q α hf)
        (leading L.table q α hf * ratio L.table q) (magnitude L.table α hf) Interacting := by
  obtain ⟨_,hm⟩ := observe h
  obtain ⟨α,n,f,hf,hp⟩ := hm.signal
  exact ⟨α,n,f,hf,hp,reconstruct h hq hp⟩

end ChargeLimit.Born
