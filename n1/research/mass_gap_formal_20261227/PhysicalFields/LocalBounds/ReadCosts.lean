import LocalBounds.ActionCosts
import LocalBounds.Columns
import LocalBounds.TermCost

/-!
# Shared error estimates for the physical outgoing actions

The charge coefficients are fixed for the initial and the entire
moving term. The only incoming estimates on the single fields are
for the unvaried blocks. Both conclusions use the same integral.
-/
noncomputable section
open MeasureTheory Set Topology Filter Asymptotics
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
open UniformGradient Compose Displace.Terms
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 4500

local notation "lo" => 𝓝[>] (0:ℝ)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {u : Continuum.Sector D} {m : Continuum.Motion u}
    {g : Continuum.Generators m} {φ : Continuum.Grading u}
    {q : Continuum.Charges g φ} {e s A : ℝ} {T : Op H}
    {P : Products (Op H)} {F : Displace.Terms E (Op H)}
    {c : Fin 2 → ℂ} {k : Fin 4 → ℂ}

theorem Compose.read_costs (he : e ∈ Ioc (0:ℝ) 1) (hs : 0 < s) (hA : 0 < A)
    (hT : ‖T‖ ≤ 1) (comm : ∀ i, Commute T (q.physical.cutQ q.cut he.1.le i) ∧
      Commute T (q.physical.cutBar q.cut he.1.le i))
    (move : ∀ i, Commute T (u.right he.1.le (g.π i)))
    (hc : 4 * (∑ i, ‖c i‖) ≤ A) (hk : 2 * (∑ i, ‖k i‖) ≤ A)
    (hm : P.Even s A) (hw : P.Odd s A) (read : P.Reads F e)
    (hz : ‖F.B F.Z‖ ≤ A * e^3 * √s) (hy : ‖F.B F.Y‖ ≤ A * (e^2 * √e) * (s * √s))
    (qz : F.q F.Z = dotted q he.1.le c (F.B F.Z))
    (qm : ∀ t ∈ Ioc 0 (Displace.stop e), F.q (F.M t) = dotted q he.1.le c (F.B (F.M t)))
    (dy : F.p F.Y = partialSum g he.1.le k (F.B F.Y))
    (integral : IntervalIntegrable F.M volume 0 (Displace.stop e)) :
    (radialTerms F).Inputs e s A ∧ ‖F.p F.Y‖ ≤ A * e * ‖F.B F.Y‖ ∧
    (radialTerms (postTerms (pair T u.Ω) F)).Inputs e s A ∧
    ‖pair T u.Ω (F.p F.Y)‖ ≤ A * e * ‖pair T u.Ω (F.B F.Y)‖ := by
  let J := pair T (u.Ω:H)
  have hJ : ∀ X, ‖J X‖ ≤ ‖X‖ := pair_contract hT u.unit
  have z := dotted_cost q he.1.le comm hc (F.B F.Z)
  have y := partial_cost g he.1 move hk (F.B F.Y)
  rw [← qz] at z
  rw [← dy] at y
  have r (t : ℝ) (ht : t ∈ Ioc 0 (Displace.stop e)) :
      ‖F.q (F.M t)‖ ≤ A * √e * ‖F.B (F.M t)‖ ∧
      ‖J (F.q (F.M t))‖ ≤ A * √e * ‖J (F.B (F.M t))‖ := by
    rw [qm t ht]
    exact dotted_cost q he.1.le comm hc _
  exact ⟨radial_inputs he hs hA hm hw read hz hy z.1 (fun t ht => (r t ht).1) integral,
    y.1,radial_inputs he hs hA (post_even J hJ hm) (post_odd J hJ hw)
      (post_reads J read) ((hJ _).trans hz) ((hJ _).trans hy) z.2
      (fun t ht => (r t ht).2) integral,y.2⟩

#print axioms XuGap.Compose.read_costs
end XuGap
