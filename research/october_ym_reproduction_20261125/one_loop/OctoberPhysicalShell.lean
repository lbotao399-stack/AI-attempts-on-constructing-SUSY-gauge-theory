import OctoberShell

set_option autoImplicit false
noncomputable section
namespace YM.OctoberShell
open YM.Stationary YM.Lattice MeasureTheory Metric

theorem record_shell_integrable {G : Gauge} {V : Jar G} {η D ε A a b : ℝ}
    (p : Orion V η D ε A) :
    IntegrableOn (fun x : Gaia => keelRay (amena p.μ G (p.l.combine V |>.cast)) p.a (exileE x))
      (orbShell a \ orbShell b) volume := by
  obtain ⟨_, _, _, _, hF⟩ := HouseWord.done p.rate
  exact (astute _ (keel_hold p.a hF)).mono_set (fun _ hx => shell_on hx.1)

theorem record_shell_difference {G : Gauge} {V : Jar G} {η D ε A a b : ℝ}
    (p : Orion V η D ε A) (ha : 0 < a) :
    (∫ x in orbShell a \ orbShell b,
      keelRay (amena p.μ G (p.l.combine V |>.cast)) p.a (exileE x) - (poleVec G (exileE x) : ℂ)) =
    (∫ x in orbShell a \ orbShell b,
      keelRay (amena p.μ G (p.l.combine V |>.cast)) p.a (exileE x)) -
      (∫ x in orbShell a \ orbShell b, (poleVec G (exileE x) : ℂ)) := by
  have hp : IntegrableOn (fun x : Gaia => poleVec G (exileE x)) (orbShell a \ orbShell b) volume :=
    (poleBudget ha).mono_set (fun _ hx => hx.1)
  exact integral_sub (record_shell_integrable p) hp.ofReal

theorem pure_record_integrals {G : Gauge} {V : Jar G} {η C ε : ℝ}
    (fees : V.fees η C) (grey : V.grey) (he : 0 < ε) (hη : 0 < η)
    (simple : G.Simple) (D A : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (p : Orion V η D ε A) (t : ℝ),
      0 < t → t ≤ 1 → 2*t^2 ≤ 1 → p.μ = t^3 →
      let X := amena p.μ G (p.l.combine V |>.cast)
      ‖(cartWeight : ℂ) * (∫ x in orbShell (t^2) \ orbShell (2*t^2),
        keelRay X p.a (exileE x)) + (G.slopeConstant*Real.log 2 : ℝ)‖ ≤
        11*K*t^2/(64*Real.pi^2) := by
  obtain ⟨K, hK, H⟩ := pure_records fees grey he hη simple D A
  refine ⟨K, hK, ?_⟩
  intro p t ht ht1 hb hμ
  dsimp only
  have ha : 0 < t^2 := sq_pos_of_pos ht
  have hD := H p t ht ht1 hb hμ
  dsimp only at hD
  rw [record_shell_difference p ha, integral_complex_ofReal] at hD
  have hp := pure_shell G ha (show t^2 ≤ 2*t^2 by linarith) hb
  rw [show 2*t^2/t^2 = 2 by field_simp [ht.ne']] at hp
  have hc := congrArg Complex.ofReal hp
  push_cast at hc
  rw [← Complex.norm_of_nonneg cart_weight_pos.le, ← norm_mul, mul_sub, hc] at hD
  simpa using hD

#print axioms sphere_error
#print axioms record_shell_integrable
#print axioms record_shell_difference
#print axioms pure_record_integrals
end YM.OctoberShell
