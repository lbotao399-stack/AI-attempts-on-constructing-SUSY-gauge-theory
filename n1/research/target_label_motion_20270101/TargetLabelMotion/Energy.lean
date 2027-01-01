import TargetReconstruction.Statements.OneInputs

/-! The sign in the actual schedule and a finite cluster point of the energies.
No selection theorem or zero-energy conclusion is used. -/

namespace TargetLabelMotion
open Matrix Complex TargetReconstruction Paper
open scoped ComplexConjugate
noncomputable section
open Set Filter
open scoped Topology

variable {P : Energy.Schedules} {x B : ℝ} {k m : ℕ → ℕ} {H r e : ℕ → ℝ}

theorem selected_sign (E : P.Estimates) (hx : x ∈ P.model.window)
    (hk : StrictMono k) (hm : StrictMono m)
    (seen : ∀ i, P.model.Seen x (m i) k (H i) (r i))
    (bound : ∀ i, H i ≤ B)
    (en : ∀ i, Tendsto (fun j => P.model.en (m i) (k j) x) atTop (𝓝 (e i))) :
    ∀ ε > 0, ∀ᶠ i in atTop, -e i ≤ ε := by
  have hi : x ∈ Ioo P.lo P.hi := by
    change P.lo + P.C₁ ≤ x ∧ x ≤ P.hi - P.C₁ at hx
    have hp := E.C₁
    constructor <;> linarith
  intro ε hε
  filter_upwards [hm.tendsto_atTop.eventually (E.sign 0 B ε hε)] with i h
  exact h x hi k hk (H i) (r i) (e i)
    ⟨(seen i).pos,(seen i).vacuum,(seen i).ratio,en i⟩ (bound i)

/-- The upper bound is needed only on a cofinal set. -/
theorem finite_cluster (sign : ∀ ε > 0, ∀ᶠ i in atTop, -e i ≤ ε)
    {ψ : ℕ → ℕ} (hψ : StrictMono ψ) (cap : ∃ A, ∃ᶠ i in atTop, e (ψ i) ≤ A) :
    ∃ (ℓ : ℝ) (t : ℕ → ℕ), StrictMono t ∧
      Tendsto (fun i => e (ψ (t i))) atTop (𝓝 ℓ) ∧ 0 ≤ ℓ := by
  obtain ⟨A,hA⟩ := cap
  have d : ∃ᶠ i in atTop, e (ψ i) ∈ Icc (-1) A :=
    (hA.and_eventually (hψ.tendsto_atTop.eventually (sign 1 zero_lt_one))).mono
      fun _ h => ⟨by linarith [h.2], h.1⟩
  obtain ⟨ℓ,_,t,ht,L⟩ := isCompact_Icc.tendsto_subseq' (x := fun i => e (ψ i)) d
  refine ⟨ℓ,t,ht,L,le_of_forall_pos_le_add ?_⟩
  intro ε hε
  have a : -ℓ ≤ ε := le_of_tendsto L.neg ((hψ.comp ht).tendsto_atTop.eventually (sign ε hε))
  linarith

theorem energy_cap {ψ t : ℕ → ℕ} {ℓ : ℝ} (ht : StrictMono t)
    (L : Tendsto (fun i => e (ψ (t i))) atTop (𝓝 ℓ)) :
    ∃ A, ∃ᶠ i in atTop, e (ψ i) ≤ A := by
  refine ⟨ℓ+1,frequently_atTop.mpr fun i => ?_⟩
  obtain ⟨n,hn,he⟩ := ((ht.tendsto_atTop.eventually (eventually_ge_atTop i)).and
    (L.eventually (Iic_mem_nhds (lt_add_one ℓ)))).exists
  exact ⟨t n,hn,he⟩

end
end TargetLabelMotion

#print axioms TargetLabelMotion.selected_sign
#print axioms TargetLabelMotion.finite_cluster
#print axioms TargetLabelMotion.energy_cap
