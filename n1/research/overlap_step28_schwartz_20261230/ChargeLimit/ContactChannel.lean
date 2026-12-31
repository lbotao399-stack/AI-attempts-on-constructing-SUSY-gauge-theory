import ChargeLimit.ContactTune

/-! One fixed compact witness, two very different notions of
convergence. Even bounded oscillations can be hidden from every
strictly ordered test in the selected channel. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Contact
variable {N : ℕ+}
open ChargeLimit.Finite

open Filter Ordered
open scoped SchwartzMap Topology
variable {L : Regulators} {i k : Fin 4} {b : ℕ → ℂ}

namespace Channel

variable (h : Channel L i k b)
include h

lemma grid (f : 𝓢(Points 2,ℂ)) :
    Tendsto (fun n => Cubes.quadrature (L.N n) (L.a n) (Cubes.diagonal f))
      atTop (𝓝 (trace f)) := by
  have hs : Cubes.Scaling atTop L.N L.a :=
    ⟨Eventually.of_forall h.scales.positive,h.scales.spacing,h.scales.period⟩
  rw [trace,← Cubes.diagonal_integral]
  exact hs.converges _

theorem limit {w : ℂ} (hb : Tendsto b atTop (𝓝 w)) (f : 𝓢(Points 2,ℂ)) :
    Tendsto (L.correlation (doublet i k) f) atTop (𝓝 (w * trace f)) :=
  (hb.mul (h.grid f)).congr fun n => (h.samples f n).symm

theorem criterion :
    CauchySeq (L.correlation (doublet i k) Cubes.probe) ↔ CauchySeq b := by
  constructor
  · intro hp
    obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete hp
    have hn : trace Cubes.probe ≠ 0 := Cubes.probe_detects
    have hg := h.grid Cubes.probe
    apply Tendsto.cauchySeq
    refine (hx.div hg hn).congr' ?_
    filter_upwards [hg.eventually_ne hn] with n hem
    exact (congrArg (· / Cubes.quadrature (L.N n) (L.a n) (Cubes.diagonal Cubes.probe))
      (h.samples Cubes.probe n)).trans (mul_div_cancel_right₀ _ hem)
  intro hb
  obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete hb
  exact (h.limit hx _).cauchySeq

end Channel

lemma oscillation : ¬ CauchySeq (fun n : ℕ => (-1:ℂ)^n) := by
  intro h
  obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete h
  have hu : Tendsto (fun n : ℕ => -((-1:ℂ)^n)) atTop (𝓝 x) :=
    (hx.comp (tendsto_add_atTop_nat 1)).congr fun n => by
      simp only [Function.comp_apply,pow_succ,mul_neg_one]
  have hz : x = 0 := neg_eq_self.mp (tendsto_nhds_unique hx.neg hu)
  have h1 : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 0) := by
    simpa only [hz,norm_zero,norm_pow,norm_neg,norm_one,one_pow] using hx.norm
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h1)

theorem obstruction (hs : L.Scaling) (hp : Finite.Protected L) (hne : i ≠ k) :
    ∃ z, Channel (tune L z) i k (fun n => (-1:ℂ)^n) ∧
      ¬ CauchySeq ((tune L z).correlation (doublet i k) Cubes.probe) := by
  obtain ⟨z,h⟩ := retune hs hp hne (fun n => (-1:ℂ)^n)
  exact ⟨z,h,fun he => oscillation (h.criterion.mp he)⟩

end ChargeLimit.Contact
