import ChargeLimit.FormWeak

/-! The exact right slope is the sum of the four squared
norms. If any closed charge is missing, the slopes diverge. -/
noncomputable section
open Paper Filter MeasureTheory Set
open scoped Topology InnerProductSpace SchwartzMap
namespace ChargeLimit.Heat
variable {D : Type} [AddCommGroup D] [Module ℂ D]
variable {G : Entries D} {S : ℝ → Three → D → D} {s t r : ℝ}
variable {A B T U : D →ₗ[ℂ] D} {x y : D}
open Complex Physical Flux
variable {q : Action D} {χ : Fin 3} {i : Fin 2}

variable {C : Carrier G} {u v z : C.H}

namespace Gaps

lemma quadratic_limit (w : ShiftLaw G S) (v : Bool → Fin 2 → C.H) :
    Tendsto (fun t => quadratic (fun o i => w.step C t 0 (v o i))) (𝓝[>] (0:ℝ))
      (𝓝 (quadratic v)) := by
  unfold quadratic
  exact tendsto_finsetSum _ fun i _ =>
    (((w.recovery C (v false i)).norm).pow 2).add (((w.recovery C (v true i)).norm).pow 2)

namespace Calculus
variable (b : Calculus G S q χ) (p : MatesOn G S q ⊤)
variable {f : Bool → Fin 2 → C.H}
include b p

theorem secant (h : Joint C q u f) (ht : 0 < t) :
    quadratic (fun o i => b.shifts.step C t 0 (f o i)) ≤ heatCost b.shifts C u t / t ∧
      heatCost b.shifts C u t / t ≤ quadratic f := by
  refine ⟨(le_div_iff₀' ht).mpr ?_,(div_le_iff₀' ht).mpr ?_⟩
  · simpa only [fun o i => b.damp_value p ht o i (h o i)] using b.lower p ht u
  have hc : Continuous fun v => heatCost b.shifts C v t := by unfold heatCost; fun_prop
  apply le_of_tendsto_of_tendsto ((hc.tendsto u).comp (b.shifts.recovery C u))
    ((quadratic_limit b.shifts f).const_mul t)
  filter_upwards [eventually_mem_nhdsWithin] with s hs
  simpa only [Function.comp_apply,fun o i => b.damp_value p hs o i (h o i)] using b.upper p hs ht u

theorem slope (h : Joint C q u f) :
    Tendsto (fun t => heatCost b.shifts C u t / t) (𝓝[>] (0:ℝ)) (𝓝 (quadratic f)) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' (quadratic_limit b.shifts f) tendsto_const_nhds
    (eventually_mem_nhdsWithin.mono fun _ ht => (b.secant p h ht).1)
    (eventually_mem_nhdsWithin.mono fun _ ht => (b.secant p h ht).2)

theorem form_domain (u : C.H) : FiniteCost b.shifts C u ↔ ∃ f, Joint C q u f := by
  refine ⟨b.joint_of_cost p,?_⟩
  rintro ⟨f,hf⟩
  refine ⟨quadratic f,Eventually.frequently ?_⟩
  exact eventually_mem_nhdsWithin.mono fun _ ht => (div_le_iff₀' ht).mp (b.secant p hf ht).2

theorem diverges (h : ¬ ∃ f, Joint C q u f) :
    Tendsto (fun t => heatCost b.shifts C u t / t) (𝓝[>] (0:ℝ)) atTop := by
  rw [← b.form_domain p u] at h
  apply tendsto_atTop.2
  intro M
  have he : ∀ᶠ t in 𝓝[>] (0:ℝ), ¬ heatCost b.shifts C u t ≤ t * M :=
    not_frequently.mp (fun hm => h ⟨M,hm⟩)
  filter_upwards [eventually_mem_nhdsWithin,he] with t ht he
  exact (le_div_iff₀' ht).mpr (not_le.mp he).le

end Calculus
end Gaps
end ChargeLimit.Heat
