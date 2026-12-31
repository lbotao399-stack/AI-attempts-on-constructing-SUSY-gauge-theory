import ChargeLimit.AxialWindow
import ChargeLimit.CountedSigned

/-! Consequences for one limiting table, or for an arbitrary signed
sector law. Vanishing of the mean is kept distinct from vanishing
in an individual vacuum. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped Topology SchwartzMap
namespace ChargeLimit.Finite
open Ordered Physical

def Protected (L : Regulators) : Prop := ∀ n, IndexWindow (L.N n) L.c

variable {L : Regulators} {k : ℕ} {l : Fin k → Paper.Field} {f : 𝓢(Points k,ℂ)}

theorem zero_word {D : Data} (h : ∀ f : 𝓢(Points k,ℂ), TimeOrdered f → D.get l f = 0)
    (t : Fin k → Test) : D.moment (List.ofFn fun i => (l i,t i)) = 0 := by
  have hp : Provides D l (fun _ => 0) :=
    ⟨differentiableOn_const _,fun f hf => by simp [project,h f hf]⟩
  have ht : Tendsto (D.smeared l t) (𝓝[>] 0) (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have he (x : Points k) : D.extension l (shifted ε x) = 0 := hp.eq (shifted_inside hε x)
    simp [Data.smeared,he]
  have h0 (m : ℕ) (e : m = k) :
      limUnder (𝓝[>] (0:ℝ)) (D.smeared (fun i => l (Fin.cast e i))
        (fun i => t (Fin.cast e i))) = 0 := by
    subst m
    exact ht.limUnder_eq
  simp only [Data.moment,List.get_ofFn]
  exact h0 _ (List.length_ofFn (f:=fun i => (l i,t i)))

theorem Protected.vanishes (h : Protected L) (hc : L.Converges)
    (he : ∀ᶠ n in atTop, ∀ i, EigenRow (L.Z n) (l i))
    (hn : (∏ i, phase (l i)) ≠ 1) (hf : TimeOrdered f) :
    L.table.get l f = 0 := by
  apply tendsto_nhds_unique (hc.limit l f hf)
  exact tendsto_const_nhds.congr' (he.mono fun n hm =>
    ((h n).axial (L.β n) |>.selection hm hn (L.a n) hf).symm)

theorem Protected.odd_bilinears (h : Protected L) (hc : L.Converges)
    (hl : ∀ i, ¬ (l i).fermionic) (hk : Odd k) (hf : TimeOrdered f) :
    L.table.get l f = 0 :=
  tendsto_nhds_unique (hc.limit l f hf) (tendsto_const_nhds.congr fun n =>
    ((h n).axial (L.β n) |>.odd_bilinears (hc.parity n) hl hk (L.a n) hf).symm)

theorem Protected.odd_moment (h : Protected L) (hc : L.Converges)
    (hl : ∀ i, ¬ (l i).fermionic) (hk : Odd k) (t : Fin k → Test) :
    L.table.moment (List.ofFn fun i => (l i,t i)) = 0 :=
  zero_word (fun _ => h.odd_bilinears hc hl hk) t

theorem Protected.odd_mean (h : Protected L) {S : Type} [MeasurableSpace S] {P : Measure S}
    {D : S → Data} (hs : SignedLimits L P D) (hl : ∀ i, ¬ (l i).fermionic) (hk : Odd k)
    (hf : TimeOrdered f) : (∫ s, (D s).get l f ∂P) = 0 :=
  (tendsto_nhds_unique (hs.limits l f hf).2 (hs.converges.limit l f hf)).trans
    (h.odd_bilinears hs.converges hl hk hf)

end ChargeLimit.Finite
