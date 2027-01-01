import LatticeDag.Energy.Family
import B7ActualOldVacuumFluxSign432

/-! Literal EnergyNonneg from the original bounded-deficit four-space
source, including the same current quotient m/a. Target imports not replayed. -/
noncomputable section
open Filter Topology Set LatticeGap LatticeDag LatticeDag.Energy

namespace B7ActualOldVacuumSign
variable {fam:CouplingFamily}(S:Disk fam)

theorem actual_energy_nonneg_of_extracted_flux
    (hExtract:∀ (B:ℝ)(p:ℕ→ℕ),StrictMono p→
      ∀ (δ:ℕ→ℝ)(c:ℕ→ℕ→ℕ)(H r e:ℕ→ℝ),
        (∀n,δ n∈Ioo fam.lo fam.hi) →
        (∀n,StrictMono (c n)) →
        (∀n,LimitsAt S (δ n) (p n) (c n) (H n) (r n) (e n)) →
        (∀n,H n≤B) →
        ∃ q:ℕ→ℕ,StrictMono q ∧ ∃ m a:ℝ,0<a ∧
          Tendsto (e ∘ q) atTop (𝓝 (-(m/a))) ∧
          ∃ A E:ℕ→ℝ,(∀R,0≤A R) ∧
            (∀R,2*A R≤ -2*m+E R) ∧ Tendsto E atTop (𝓝 0)):
    EnergyNonneg S:=by
  intro B ε hε
  by_contra bad
  have hb:=not_eventually.mp bad
  obtain ⟨p,hp,hoff⟩:=Filter.extraction_of_frequently_atTop hb
  push_neg at hoff
  choose δ hδ c hc H r e he hB hneg using hoff
  obtain ⟨q,hq,m,a,ha,ht,A,E,hPos,hFlux,hE⟩:=hExtract B p hp δ c H r e hδ hc he hB
  have hn:=flux_sign m a ha A E hPos hFlux hE
  have hlim:-(m/a)≤-ε:=le_of_tendsto ht (Eventually.of_forall fun n=>by linarith [hneg (q n)])
  linarith

end B7ActualOldVacuumSign
