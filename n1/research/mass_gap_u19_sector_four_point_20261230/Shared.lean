import SectorFourth.Probability

/-! A common subsequence and one full-measure set for any finite collection. -/
noncomputable section
namespace SectorFourth
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology MeasureTheory GoT GoT.Theory LatticeGap
open scoped InnerProductSpace ComplexConjugate
variable {T : Theory} {D : Decomposition T}
variable {α J : Type} [MeasurableSpace α] {μ : Measure α}

theorem along {f : J → ℕ → α → ℂ} {c : J → ℂ}
    (h : ∀ i, TendstoInMeasure μ (f i) atTop (fun _ => c i)) (s : Finset J) :
    ∃ p : ℕ → ℕ, StrictMono p ∧
      ∀ᵐ a ∂μ, ∀ i ∈ s, Tendsto (fun n => f i (p n) a) atTop (𝓝 (c i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨id,strictMono_id,Eventually.of_forall fun _ i hi => by simp at hi⟩
  | @insert i s _ ih =>
    obtain ⟨p,hp,hs⟩ := ih
    obtain ⟨q,hq,hi⟩ := ((h i).comp hp.tendsto_atTop).exists_seq_tendsto_ae
    refine ⟨p ∘ q,hp.comp hq,?_⟩
    filter_upwards [hs,hi] with a ha hb j hj
    rcases Finset.mem_insert.mp hj with hji | hjs
    · exact hji.symm ▸ hb
    · exact (ha j hjs).comp hq.tendsto_atTop

theorem simultaneous [Fintype J] (hd : Decomposes D) {w : J → ℕ → Block T} {c : J → ℂ}
    (h : ∀ i, MomentLimit T (w i) (c i)) :
    ∃ p : ℕ → ℕ, StrictMono p ∧
      ∀ᵐ a ∂D.μ, ∀ i, Tendsto (fun n => vev (D.F a).theory (w i (p n))) atTop (𝓝 (c i)) := by
  obtain ⟨p,hp,hs⟩ := along (fun i => (h i).measure hd) Finset.univ
  exact ⟨p,hp,hs.mono fun _ ha i => ha i (Finset.mem_univ i)⟩

#print axioms SectorFourth.along
#print axioms SectorFourth.simultaneous

end SectorFourth
end
