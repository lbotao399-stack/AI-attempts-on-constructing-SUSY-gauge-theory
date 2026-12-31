import ChiralAlignment.Transport

/-! The terminal cutoff may vary independently of the observation level. Only the lower endpoint has to go to infinity. -/

noncomputable section

open Filter Topology Set Function
open Complex ChargedWave
namespace ChiralAlignment

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {q N : ℕ → ℕ} {s : ℕ → ℕ → Step} {b : ℕ → ℝ}

theorem ratio_limit (hb : Summable b) (hq : Tendsto q atTop atTop)
    (price : ∀ᶠ i in atTop, Allow (s i) b (q i) (N i)) :
    Tendsto (fun i => tail (s i) (q i) (N i)) atTop (𝓝 1) := by
  refine Metric.tendsto_nhds.mpr fun ε p => ?_
  filter_upwards [hq.eventually (uniform hb p),price] with i h a
  rw [dist_eq_norm_sub]
  exact h _ _ a

theorem mix_limit {u v : ℕ → V} {a d : V} {r : ℕ → ℝ}
    (l : Tendsto r atTop (𝓝 1)) (ha : Tendsto u atTop (𝓝 a)) (hd : Tendsto v atTop (𝓝 d)) :
    Tendsto (fun i => mixBy (r i) (u i) (v i)) atTop (𝓝 a) := by
  conv_rhs => rw [← change_one a d]
  exact tendsto_const_nhds.smul ((ha.add hd).add
    ((Complex.continuous_ofReal.continuousAt.tendsto.comp l).smul (ha.sub hd)))

def intrinsic (s : ℕ → Step) (q N : ℕ) (u v : V) :=
  ((even s q N : ℂ)⁻¹) • forward s q N u v

theorem transported {u v : ℕ → V} {a d : V}
    (hb : Summable b) (hq : Tendsto q atTop atTop)
    (price : ∀ᶠ i in atTop, Allow (s i) b (q i) (N i))
    (ha : Tendsto u atTop (𝓝 a)) (hd : Tendsto v atTop (𝓝 d)) :
    Tendsto (fun i => intrinsic (s i) (q i) (N i) (u i) (v i)) atTop (𝓝 (a,d)) := by
  have r := ratio_limit hb hq price
  refine ((mix_limit r ha hd).prodMk_nhds (mix_limit r hd ha)).congr' ?_
  filter_upwards [price] with i h
  obtain ⟨f,g⟩ := undo _ _ _ (u i) (v i) (even_ne h)
  exact Prod.ext f.symm g.symm

omit [NormedSpace ℂ V] in
theorem absorb {v w : ℕ → V} {z : V} (u : Tendsto w atTop (𝓝 z))
    (e : Tendsto (fun i => v i - w i) atTop (𝓝 0)) : Tendsto v atTop (𝓝 z) := by
  simpa using e.add u

end ChiralAlignment

#print axioms ChiralAlignment.ratio_limit
#print axioms ChiralAlignment.mix_limit
#print axioms ChiralAlignment.transported
#print axioms ChiralAlignment.absorb
