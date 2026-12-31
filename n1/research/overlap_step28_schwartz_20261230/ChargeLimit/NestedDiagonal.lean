import Mathlib.Order.Filter.Curry
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-! Extract a single increasing pair of indices for a countably
generated family of requirements. No countable basis of the curried
filter itself is used. -/
noncomputable section
open Filter
open scoped Topology
namespace ChargeLimit.Coordinates

abbrev Stage := ℕ × ℕ

def nested : Filter Stage := atTop.curry atTop

instance : NeBot nested := by
  constructor
  intro h
  have he : ∀ᶠ _ in nested, False := by rw [h]; simp
  obtain ⟨i,hi⟩ := (eventually_curry_iff.mp he).exists
  exact hi.exists.choose_spec

theorem nested_iff {Q : Stage → Prop} :
    (∀ᶠ s in nested, Q s) ↔ ∀ᶠ i in atTop, ∀ᶠ j in atTop, Q (i,j) :=
  eventually_curry_iff

theorem nested_of_limits {E : Type*} [PseudoMetricSpace E] (f : Stage → E)
    {u : ℕ → E} {v : E} (hi : ∀ᶠ i in atTop, Tendsto (fun j => f (i,j)) atTop (𝓝 (u i)))
    (ho : Tendsto u atTop (𝓝 v)) : Tendsto f nested (𝓝 v) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  apply nested_iff.mpr
  filter_upwards [hi,Metric.tendsto_nhds.mp ho (ε/2) (half_pos hε)] with i ht ha
  filter_upwards [Metric.tendsto_nhds.mp ht (ε/2) (half_pos hε)] with j hb
  exact (dist_triangle _ (u i) _).trans_lt ((add_lt_add hb ha).trans_eq (add_halves _))

theorem diagonal {f : Filter Stage} [f.IsCountablyGenerated] (h : nested ≤ f)
    {V : Stage → Prop} (hv : ∀ᶠ s in nested, V s) :
    ∃ σ : ℕ → Stage, StrictMono (Prod.fst ∘ σ) ∧ StrictMono (Prod.snd ∘ σ) ∧
      (∀ n, V (σ n)) ∧ Tendsto σ atTop f := by
  let g : Filter Stage := f ⊓ (atTop ×ˢ atTop) ⊓ 𝓟 {s | V s}
  have hg : nested ≤ g := le_inf (le_inf h curry_le_prod) (le_principal_iff.mpr hv)
  haveI : NeBot g := (inferInstance : NeBot nested).mono hg
  obtain ⟨u,hu⟩ := g.exists_seq_tendsto
  obtain ⟨hf,hs⟩ := tendsto_inf.mp hu
  obtain ⟨ht,hp⟩ := tendsto_inf.mp hf
  obtain ⟨n₀,hn⟩ := eventually_atTop.mp (tendsto_principal.mp hs)
  let v := fun n => u (n + n₀)
  have hm : Tendsto v atTop (atTop ×ˢ atTop) := hp.comp (tendsto_add_atTop_nat n₀)
  obtain ⟨a,ha,hx⟩ := strictMono_subseq_of_tendsto_atTop (tendsto_fst.comp hm)
  obtain ⟨b,hb,hy⟩ := strictMono_subseq_of_tendsto_atTop
    ((tendsto_snd.comp hm).comp ha.tendsto_atTop)
  exact ⟨v ∘ a ∘ b,hx.comp hb,hy,fun n => hn _ (Nat.le_add_left n₀ (a (b n))),
    ((ht.comp (tendsto_add_atTop_nat n₀)).comp ha.tendsto_atTop).comp hb.tendsto_atTop⟩

theorem simultaneous {ι : Type*} [Countable ι] {f : Filter Stage} [f.IsCountablyGenerated]
    (h : nested ≤ f) {V : Stage → Prop} (hv : ∀ᶠ s in nested, V s)
    {Q : ι → Stage → Prop} (hq : ∀ i, ∀ᶠ s in nested, Q i s) :
    ∃ σ : ℕ → Stage, StrictMono (Prod.fst ∘ σ) ∧ StrictMono (Prod.snd ∘ σ) ∧
      (∀ n, V (σ n)) ∧ Tendsto σ atTop f ∧ ∀ i, ∀ᶠ n in atTop, Q i (σ n) := by
  let a := fun i => {s | Q i s}
  let g := ⨅ i, 𝓟 (a i)
  haveI : IsCountablyGenerated g := isCountablyGenerated_seq a
  have hg : nested ≤ g := le_iInf (fun i => le_principal_iff.mpr (hq i))
  obtain ⟨σ,hx,hy,hV,ht⟩ := diagonal (le_inf h hg) hv
  obtain ⟨hf,hg⟩ := tendsto_inf.mp ht
  exact ⟨σ,hx,hy,hV,hf,fun i => tendsto_principal.mp (tendsto_iInf.mp hg i)⟩

end ChargeLimit.Coordinates
