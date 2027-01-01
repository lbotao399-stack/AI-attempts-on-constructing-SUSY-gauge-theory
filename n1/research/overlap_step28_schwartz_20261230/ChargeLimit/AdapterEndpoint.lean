import ChargeLimit.AdapterFaces
import ChargeLimit.AdapterMotion

/-! A single turn from the identity exits the support for every literal cutoff. -/
noncomputable section
open Paper Matrix
open scoped Topology
namespace ChargeLimit.Adapter
open Equation (Edge Mark flow spot turn score coarse)
variable {N : ℕ+} {x : Lattice N} {i : Fin 4} {a : Fin 3}
  {U : GaugeField (N*2)} {β : ℝ} {c : SU2 → ℝ}

open scoped Matrix.Norms.L2Operator
open Force (Face visits incident loop moving tr)
variable {p : Face N} {e : Edge (N*2)}

lemma cold (hc : IsCutoff c) (β : ℝ) (N : ℕ+) :
    0 < (wilsonFamily N β hc).density 1 := by
  change 0 < wilsonWeight β c (1 : GaugeField (N*2))
  refine Finset.prod_pos fun p _ => ?_
  split_ifs
  · apply mul_pos (Real.exp_pos _)
    rw [show plaquette (1 : GaugeField (N*2)) p.1 p.2.1 p.2.2 = 1 from flat p]
    exact hc.one
  exact zero_lt_one

lemma away (hc : IsCutoff c) {g : SU2} (h : tr g = 0) : c g = 0 := by
  by_contra he
  have h₁ : Force.chord g ≤ 1/1000 := hc.small _ he
  have h₂ : 0 ≤ Force.chord g := norm_nonneg _
  have h₃ := Force.energy_eq g
  rw [Force.energy,h] at h₃
  nlinarith

theorem exit (hc : IsCutoff c) (β : ℝ) (r : Bool) (e : Edge N) (a : Fin 3) :
    (wilsonFamily N β hc).density (flow r e a (Real.pi/2) 1) = 0 := by
  obtain ⟨p,hp⟩ := Finset.card_pos.mp
    (show 0 < (incident (spot r e)).card by rw [Force.six_faces]; decide)
  have he := circle hp (flat p) r a (Real.pi/2)
  rw [Real.cos_pi_div_two,mul_zero] at he
  change wilsonWeight β c (flow r e a (Real.pi/2) 1) = 0
  apply Finset.prod_eq_zero (Finset.mem_univ p)
  rw [if_pos (Force.hit_iff.mp hp).1]
  exact mul_eq_zero_of_right _ (away hc he)

theorem decline (hc : IsCutoff c) (β : ℝ) (r : Bool) (e : Edge N) (a : Fin 3) :
    ∃ s ∈ Set.Ioo 0 (Real.pi/2), 0 < (wilsonFamily N β hc).density (flow r e a s 1) ∧
      score r (wilsonFamily N β hc) e a (flow r e a s 1) < 0 :=
  falls (w:=wilsonFamily N β hc) (wilson_smooth β hc)
    (cold hc β N) (half_pos Real.pi_pos) (exit hc β r e a)

end ChargeLimit.Adapter
