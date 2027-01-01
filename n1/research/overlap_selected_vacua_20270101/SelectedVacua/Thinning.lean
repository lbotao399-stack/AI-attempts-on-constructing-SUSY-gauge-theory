import SelectedVacua.Outcome

/-! The same limit survives further extraction of either axis. One may even choose a separate inner subsequence at each period in the convergence proof. -/

noncomputable section

open Filter Topology Set Function
open scoped InnerProductSpace
open GoT GoT.Theory LatticeGap MeasureTheory
namespace SelectedVacua

variable {tr : Trajectory} {R : Renormalization tr} {s : Selection R} {v : Vacua}
variable {P : Programme} {X : Xi.Auxiliary P} {ξ : ℂ} {T : Theory}
theorem converges_along (h : IsLatticeLimit R v)
    {p : ℕ → ℕ} (hp : StrictMono p) {c : ℕ → ℕ → ℕ} (hc : ∀ i, StrictMono (c i)) :
    ∃ box : ℕ → Schwinger, ∀ k V f, TimeOrdered f →
      (∀ᶠ i in atTop, Tendsto (fun N => R.corr (p i) (c i N) V f) atTop (𝓝 (box i k V f))) ∧
      Integrable (fun l => v.corr l V f) v.μ ∧
      Tendsto (fun i => box i k V f) atTop (𝓝 (∫ l, v.corr l V f ∂v.μ)) := by
  obtain ⟨u,t⟩ := h.converges
  refine ⟨fun i => u (p i),fun k V f hf => ?_⟩
  obtain ⟨q,b,g⟩ := t k V f hf
  exact ⟨(hp.tendsto_atTop.eventually q).mono fun i a => a.comp (hc i).tendsto_atTop,
    b,g.comp hp.tendsto_atTop⟩

theorem Constructed.sub (h : Constructed R v ξ) {p c : ℕ → ℕ} (hp : StrictMono p)
    (hc : StrictMono c) : Constructed (R.sub p c hp hc) v ξ :=
  ⟨⟨converges_along h.1 hp (c := fun _ => c) (fun _ => hc),h.1.continues,h.1.onto,
    h.1.dim,h.1.star,h.1.bounded,h.1.null⟩,h.2⟩

def Stable (s : Selection R) : Prop :=
  ∃ v ξ, Readout s.S v ∧ ∀ (p c : ℕ → ℕ) (hp : StrictMono p) (hc : StrictMono c),
    Constructed (R.sub (s.p ∘ p) (s.c ∘ c) (s.hp.comp hp) (s.hc.comp hc)) v ξ

theorem stable_iff (s : Selection R) : Stable s ↔ Resolved s := by
  constructor
  · rintro ⟨y,b,t,d⟩
    exact ⟨y,b,d id id strictMono_id strictMono_id,t⟩
  rintro ⟨y,b,d,t⟩
  exact ⟨y,b,t,fun _ _ hp hc => d.sub hp hc⟩

end SelectedVacua

#print axioms SelectedVacua.converges_along
#print axioms SelectedVacua.Constructed.sub
#print axioms SelectedVacua.stable_iff
