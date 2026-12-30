import Mathlib

noncomputable section
open Filter
open scoped Topology

namespace OriginalActualGroundCentreCharge851

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
  (D : Submodule ℂ H) {I : Type*}

/-- Original Sectors Theorem2(b)(2), and the genuine word Ward operator
identity. The centre is constructed on the ground first, not assumed
to commute with the charge. The charge kills both actual ground vectors. -/
theorem centreCharge_word (A deltaA : I → D →ₗ[ℂ] D)
    (q z : D →ₗ[ℂ] D) (Ω Ωz : D) (parity : I → ℂ)
    (hq : q Ω = 0) (hqz : q Ωz = 0)
    (hzA : ∀ i, z (A i Ω) = A i Ωz)
    (hzδ : ∀ i, z (deltaA i Ω) = deltaA i Ωz)
    (ward : ∀ i v, q (A i v) = deltaA i v + parity i • A i (q v))
    (i : I) :
    q (z (A i Ω)) = z (q (A i Ω)) := by
  rw [hzA i, ward i Ωz, hqz, map_zero, smul_zero, add_zero,
    ward i Ω, hq, map_zero, smul_zero, add_zero, hzδ i]

/-- Extend the exact word identity to the true common smooth graph,
before registering bounded energy cuts in the central RN algebra.
zH is the literal bounded extension of the original ground operator;
its covariance with energy E is the original translation identity. -/
theorem centreCharge_graph (A deltaA : I → D →ₗ[ℂ] D)
    (q z : D →ₗ[ℂ] D) (Ω Ωz : D) (parity : I → ℂ)
    (hq : q Ω = 0) (hqz : q Ωz = 0)
    (hzA : ∀ i, z (A i Ω) = A i Ωz)
    (hzδ : ∀ i, z (deltaA i Ω) = deltaA i Ωz)
    (ward : ∀ i v, q (A i v) = deltaA i v + parity i • A i (q v))
    (E : D →ₗ[ℂ] H) (zH : H →L[ℂ] H) (C : ℝ) (hC : 0 ≤ C)
    (hz : ∀ v : D, (z v : H) = zH (v : H))
    (hE : ∀ v : D, E (z v) = zH (E v))
    (hbound : ∀ v, ‖(q v : H)‖ ≤ C * ‖E v‖)
    (core : ∀ v : D, ∃ a : ℕ → D,
      (∀ n, a n ∈ Submodule.span ℂ (Set.range (fun i => A i Ω))) ∧
      Tendsto (fun n => E (a n - v)) atTop (𝓝 0)) :
    ∀ v : D, q (z v) = z (q v) := by
  let comm : D →ₗ[ℂ] D := q.comp z - z.comp q
  have hzcomm (i : I) : comm (A i Ω) = 0 :=
    sub_eq_zero.mpr (centreCharge_word D A deltaA q z Ω Ωz parity hq hqz hzA hzδ ward i)
  have hs : Submodule.span ℂ (Set.range (fun i => A i Ω)) ≤ LinearMap.ker comm := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact hzcomm i
  have hb (v : D) : ‖(comm v : H)‖ ≤ (2 * C * ‖zH‖) * ‖E v‖ := by
    have h1 := hbound (z v)
    rw [hE] at h1
    have h2 := mul_le_mul_of_nonneg_left (zH.le_opNorm (E v)) hC
    have h3 : ‖(z (q v) : H)‖ ≤ ‖zH‖ * (C * ‖E v‖) := by
      rw [hz]
      exact (zH.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (hbound v) (norm_nonneg _))
    have h4 : ‖(comm v : H)‖ ≤ ‖(q (z v) : H)‖ + ‖(z (q v) : H)‖ := by
      exact norm_sub_le _ _
    calc
      ‖(comm v : H)‖ ≤ _ := h4
      _ ≤ C * (‖zH‖ * ‖E v‖) + ‖zH‖ * (C * ‖E v‖) :=
        add_le_add (h1.trans h2) h3
      _ = _ := by ring
  intro v
  obtain ⟨a, ha, hlim⟩ := core v
  have ha0 (n : ℕ) : comm (a n) = 0 := hs (ha n)
  have hn : Tendsto (fun n => ‖E (a n - v)‖) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp hlim
  have hq0 : Tendsto (fun n => ‖(comm (a n - v) : H)‖) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => norm_nonneg _) (fun n => hb _)
    have hC' : Tendsto (fun _ : ℕ => 2*C*‖zH‖) atTop (𝓝 (2*C*‖zH‖)) := tendsto_const_nhds
    simpa using hC'.mul hn
  have ht : Tendsto (fun _ : ℕ => ‖(comm v : H)‖) atTop (𝓝 0) := by
    convert hq0 using 1
    funext n
    simp [map_sub, ha0]
  have he := tendsto_nhds_unique tendsto_const_nhds ht
  have hc : comm v = 0 := Subtype.ext (norm_eq_zero.mp he)
  exact sub_eq_zero.mp hc

#print axioms centreCharge_word
#print axioms centreCharge_graph

end OriginalActualGroundCentreCharge851
