import ChargeLimit.BornObservation

/-! Data at order two fix the modulus of w, and a witness at
that order fixes the projective current coefficients. -/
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
open LatticeWard
variable {q : 𝓢(Points 2,ℂ)}

lemma measure_compare (he : Agrees D E 2) (hq : TimeOrdered q) (z y : ℂ) :
    measurement D z y q = measurement E z y q := by
  unfold measurement divergenceTest
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun d _ => ?_
  rw [he _ _ (diff_supported hq _)]

theorem Observed.modulus (h : Observed D M z y w) (g : Observed E N u v t)
    (he : Agrees D E 2) : ‖w‖ = ‖t‖ := by
  obtain ⟨α,n,f,hf,hp⟩ := h.positive
  have hd := h.second.compare g.second he (derivative_length α (supported.compact hf))
  have hn := h.second.compare g.second he (norm_length α (supported.compact hf))
  rw [h.energy,g.energy,← hn] at hd
  have heq := mul_right_cancel₀ hp hd
  have hr : ‖w‖^2 = ‖t‖^2 := by exact_mod_cast heq
  nlinarith [norm_nonneg w,norm_nonneg t]

theorem Observed.ratio (h : Observed D M z y w) (hq : Witness D q) :
    z ≠ 0 ∧ y = z * Born.ratio D q := by
  have e := hq.forced h.conserved
  exact ⟨fun hz => h.nonzero hz (by rw [e,hz,zero_mul]),e⟩

theorem Observed.parallel (_h : Observed D M z y w) (g : Observed E N u v t)
    (he : Agrees D E 2) (hq : Witness D q) : u ≠ 0 ∧ v = u * Born.ratio D q := by
  have hv : measurement D u v q = 0 := by
    rw [measure_compare he hq.1]
    exact g.conserved 0 (.inl rfl) spectator _ hq.1
  have e := (hq.cancellation _ _).mp hv
  exact ⟨fun hu => g.nonzero hu (by rw [e,hu,zero_mul]),e⟩

end ChargeLimit.Born
