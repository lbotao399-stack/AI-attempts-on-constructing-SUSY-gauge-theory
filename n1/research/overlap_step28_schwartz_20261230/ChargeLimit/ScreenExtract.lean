import ChargeLimit.ScreenMargin

/-! Extract convergent coefficients and zero residual along one refining filter. No countability or subsequence assumption on the original filter. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped SchwartzMap Topology InnerProductSpace
namespace ChargeLimit.Screen
open Ordered Physical LatticeWard GNS
variable {L : Regulators} {B : TestFamily} {D E : Data}
variable {z y w : ℂ} {R : QuantumTheory} {m : Word → ℂ}
variable {p : Triple} {ι : Type} {l g : Filter ι} {P : ι → Triple}
variable {d : ι → ℝ} {t : ℝ}

theorem Achieves.extract (h : Achieves l P d t) (ht : 0 < t) :
    ∃ p : Triple, t ≤ margin p ∧ ∃ g : Filter ι, g.NeBot ∧ g ≤ l ∧
      Tendsto P g (𝓝 p) ∧ Tendsto d g (𝓝 0) := by
  let f := l ⊓ comap d (𝓝 0)
  have hh : ∃ᶠ i in f, P i ∈ {q : Triple | t ≤ margin q} := by
    apply frequently_iff.mpr
    intro U hU
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_inf_iff.mp hU
    obtain ⟨c,hc,hs⟩ := mem_comap.mp hb
    obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp hc
    obtain ⟨i,hi,ht',hd⟩ := frequently_iff.mp (h ε hε) ha
    exact ⟨i,⟨hi,hs (he hd)⟩,ht'⟩
  obtain ⟨p,hp,hf⟩ := (compact_margin ht).exists_mapClusterPt_of_frequently hh
  refine ⟨p,hp,f ⊓ comap P (𝓝 p),?_,inf_le_left.trans inf_le_left,
    tendsto_iff_comap.mpr inf_le_right,tendsto_iff_comap.mpr (inf_le_left.trans inf_le_right)⟩
  apply inf_neBot_iff.mpr
  intro a ha b hb
  obtain ⟨c,hc,hs⟩ := mem_comap.mp hb
  obtain ⟨i,hi,hc'⟩ := frequently_iff.mp (mapClusterPt_iff_frequently.mp hf c hc) ha
  exact ⟨i,hi,hs hc'⟩

theorem Achieves.le (h : Achieves l P d t) (ht : 0 < t) (hp : Tendsto P l (𝓝 p)) :
    t ≤ margin p := by
  obtain ⟨q,hq,g,_,hl,hf,_⟩ := h.extract ht
  rwa [tendsto_nhds_unique hf (hp.mono_left hl)] at hq

end ChargeLimit.Screen
