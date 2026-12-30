Exact native current author 27e9295f Paper.GluinoForm import, shared exact `referee-exact/author-27e-step07` priority and baseline YM pinned project. Lean v4.32 trust zero warningsAsError exit0. Same-fermion-lattice direct Controlled receiver from actual overlap(cut,U), arbitrary finite-range additive matrix Qgram with entry bound, zero outside radius, AgreeNear exact read, actual supplied HasGap and Regular, uses exact native step02, overlap_local, finite_range, controlled_of_gap, no corner average equality. Geometry/gap suppliers still mathematical. Exact source and log:
931e72b96dab836820f246d6bc5b6b40efa0b10a1dc870641c878c13ed10bc95  t06-uv20/donor/Step08ActualOverlapControlled.lean
da6896d0fc6fdba4fc3500dadf2ddc375a9fda3fa0bd5e77cc424851010471f3  t06-uv20/donor/Step08ActualOverlapControlled.olean
44f721f91fbc5bdbbaec84dac85af93f610fcbfb0f87ae402f22746af1ed9a38  t06-uv20/donor/step08-actual-overlap-controlled-replay.log
import Paper.GluinoForm

namespace Paper
open Matrix Complex
open scoped Matrix.Norms.L2Operator
noncomputable section

/-- Direct actual overlap receiver for any literal finite-range addition, including
the rectangular unsigned Gram on the very same fermion-lattice gauge field.
No comparison to the corner-cell gluinoAverage occurs. -/
theorem actual_overlap_plus_finite_range_controlled
    {c B : ℝ} (hc : 0<c) (hB : 0 ≤ B) (l : ℕ) :
    ∃ C r : ℝ, 0<C ∧ 0<r ∧ r<1 ∧
    ∀ (N : ℕ+) (cut : Lattice N) (S : Set (GaugeField N))
      (Qgram : GaugeField N → FieldOp N),
      (∀ U ∈ S, Regular U) →
      (∀ U ∈ S, HasGap c (overlap cut U + Qgram U)) →
      (∀ U ∈ S, ∀ p q, ‖Qgram U p q‖ ≤ B) →
      (∀ U ∈ S, ∀ p q, l < distance p.1 q.1 → Qgram U p q=0) →
      (∀ U ∈ S, ∀ V ∈ S, ∀ p q, AgreeNear p.1 l U V → Qgram U p q=Qgram V p q) →
      Controlled S (fun U => overlap cut U + Qgram U) c C r := by
  obtain ⟨ρ,h0,h1,h2⟩ := half_rate
  have r1 : 1 ≤ ρ⁻¹ := (one_le_inv₀ h0).mpr h1.le
  have step : ∀ m k : ℕ, m ≤ 2*k+2 → (511/512:ℝ)^k ≤ ρ⁻¹^2*ρ^m := fun m k h => by
    rw [← h2,← pow_mul,inv_pow,inv_mul_eq_div,le_div_iff₀ (by positivity),← pow_add]
    exact pow_le_pow_of_le_one h0.le h1.le (by omega)
  let C0 : ℝ := 512*ρ⁻¹^2+2*B*(ρ⁻¹)^l
  have hC0 : 0<C0 := by dsimp [C0]; positivity
  obtain ⟨C,r,hC,hr0,hr1,H⟩ :=
    controlled_of_gap (Fin 4 × Fin 3) hc hC0 h0 h1
  refine ⟨C,r,hC,hr0,hr1,?_⟩
  intro N cut S Qgram hreg gap b z a
  obtain ⟨f1,f2⟩ := finite_range hB h0 h1 l b z a
  apply H N S (fun U => overlap cut U + Qgram U) gap
  · intro U hU p q
    rw [Matrix.add_apply]
    calc
      _ ≤ ‖overlap cut U p q‖+‖Qgram U p q‖ := norm_add_le _ _
      _ ≤ (512*ρ⁻¹^2)*ρ^distance p.1 q.1+
          (2*B*(ρ⁻¹)^l)*ρ^distance p.1 q.1 := by
        refine add_le_add ?_ (f1 U hU p q)
        refine ((step02 cut U (hreg U hU)).2.2.2.2 p q).trans ?_
        calc
          _ ≤ 512*(ρ⁻¹^2*ρ^distance p.1 q.1) := by
            gcongr
            · norm_num
            · exact step _ _ (by omega)
          _ = _ := by ring
      _ = _ := by dsimp [C0]; ring
  · intro U hU V hV p q R h
    simp only [Matrix.add_apply]
    rw [add_sub_add_comm]
    calc
      _ ≤ ‖overlap cut U p q-overlap cut V p q‖+
          ‖Qgram U p q-Qgram V p q‖ := norm_add_le _ _
      _ ≤ (512*ρ⁻¹^2)*ρ^R+(2*B*(ρ⁻¹)^l)*ρ^R := by
        refine add_le_add ?_ (f2 U hU V hV p q R h)
        rcases Nat.eq_zero_or_pos R with z | z
        · subst z
          refine (norm_sub_le _ _).trans ((add_le_add (entry_near cut U (hreg U hU) p q)
            (entry_near cut V (hreg V hV) p q)).trans ?_)
          have := one_le_pow₀ (n:=2) r1
          rw [pow_zero,mul_one]; linarith
        · refine (overlap_local cut U V (hreg U hU) (hreg V hV) p q ((R-1)/2)
            (fun y i d => h y i (d.trans (by omega)))).trans ?_
          rw [mul_assoc]; gcongr; exact step _ _ (by omega)
      _ = _ := by dsimp [C0]; ring

#print axioms actual_overlap_plus_finite_range_controlled
end
end Paper
'Paper.actual_overlap_plus_finite_range_controlled' depends on axioms: [propext, Classical.choice, Quot.sound]
