import SelectedVacua.Budget
import SelectedVacua.Stages
import NativeStages.Attainable
import LatticeCharacter.Existence

/-! A single comparison witness pays for the excluded set. All the measurement conditions at surviving couplings remain those of the original four applications. -/

noncomputable section

open Filter Topology Set Function
open scoped InnerProductSpace
open GoT GoT.Theory LatticeGap MeasureTheory
namespace SelectedVacua

open LatticeDag LatticeDag.BoundsSplit LatticeDag.Energy LatticeDag.Compact
open LatticeDag.FieldNodes LatticeDag.Split LatticeDag.NameList LatticeDag.Construct
open LatticeDag.ChargeWitness LatticeOpen NativeStages

theorem admission (zero avg : Bool) {fam : CouplingFamily} {j l K : ℕ} (lat : Energy.Lattices fam j l) (hK : 0 < K) (S : Energy.Disk fam) {C₁ : ℝ} (h0 : 0 < C₁)
    (hI : fam.lo + 4 * C₁ ≤ fam.hi) {Q : ℕ → ℝ → Prop}
    (b : Budget S l K C₁ Q)
    (rest : ∀ δ ∈ (Energy.cut fam h0 (Recon.room h0 hI)).I, (∀ n, Q n δ) → ∀ (p c : ℕ → ℕ) (hp : StrictMono p) (hc : StrictMono c), Energy.Choice ((fam.tr δ).sub p c hp hc) →
      BoundsSplit.VacuumLower (tr := (fam.tr δ).sub p c hp hc) (fun i N => S.w δ (p i) (c N)) →
      ∃ (P : Programme) (p' c' : ℕ → ℕ) (hp' : StrictMono p') (hc' : StrictMono c'), massless P.tr = massless (((fam.tr δ).sub p c hp hc).sub p' c' hp' hc') ∧
        ∃ op D X n o, (∃ r : ℕ, D.a₀ = 1 / (32 * 3 ^ r)) ∧ ScalarInput avg X D ∧ ListConditions n ∧ Recon.Quarter.QuarterConditions P.R n ∧ (if zero then Massless P D o ∧ StageZero P op D X n o else StageOpen P op D X n o)) :
    ∃ x, (∀ n, Q n x) ∧ Carries (fam.tr x) zero := by
  obtain ⟨δ,hδ,hQ,p,c,hp,hc,ch,lower⟩ := within_budget lat hK S h0 hI b
  obtain ⟨P, p', c', hp', hc', e, op, D, X, n, o, a, r, li, q, h⟩ :=
    rest δ hδ hQ p c hp hc ch lower
  have ex : ExplicitLattice P.tr j _ := ExplicitLattice.of_massless e (((lat.explicit δ).sub hp hc).sub hp' hc')
  have g := ex.grid a
  have cp := choice_of_massless e (ch.sub hp' hc')
  have ren : OneMap.Renorm X D := by
    cases avg
    · exact r
    · obtain ⟨_,y⟩ := r
      exact y.renorm g.sites
  refine ⟨δ,hQ,p ∘ p',c ∘ c',hp.comp hp',hc.comp hc',P,X,e,?_⟩
  cases zero
  · exact ⟨by simp,cp,on_stage h g ren cp li q⟩
  · obtain ⟨w,t⟩ := h
    exact ⟨fun _ => w.mass,cp,on_massless_stage t w g ren cp li q⟩

end SelectedVacua

#print axioms SelectedVacua.admission
