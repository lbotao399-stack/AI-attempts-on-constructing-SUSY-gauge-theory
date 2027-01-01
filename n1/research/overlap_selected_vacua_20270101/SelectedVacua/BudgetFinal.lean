import SelectedVacua.Rejected
import SelectedVacua.Final

/-! The rejected couplings can have positive measure strictly below the same witness integral. Invoke the original gap theorem only after constructing the vacua. -/

noncomputable section

open Filter Topology Set Function
open scoped InnerProductSpace
open GoT GoT.Theory LatticeGap MeasureTheory
namespace SelectedVacua

open LatticeDag LatticeDag.BoundsSplit LatticeDag.Energy LatticeDag.Compact
open LatticeDag.FieldNodes LatticeDag.Split LatticeDag.NameList LatticeDag.Construct
open LatticeDag.ChargeWitness LatticeOpen NativeStages

theorem under_budget (zero avg : Bool) {fam : CouplingFamily} {j l K : ℕ} (lat : Energy.Lattices fam j l) (hK : 0 < K) (S : Energy.Disk fam) {C₁ : ℝ} (h0 : 0 < C₁)
    (hI : fam.lo + 4 * C₁ ≤ fam.hi) {Q : ℕ → ℝ → Prop}
    (b : Budget S l K C₁ Q)
    (rest : ∀ δ ∈ (Energy.cut fam h0 (Recon.room h0 hI)).I, (∀ n, Q n δ) → ∀ (p c : ℕ → ℕ) (hp : StrictMono p) (hc : StrictMono c), Energy.Choice ((fam.tr δ).sub p c hp hc) →
      BoundsSplit.VacuumLower (tr := (fam.tr δ).sub p c hp hc) (fun i N => S.w δ (p i) (c N)) →
      ∃ (P : Programme) (p' c' : ℕ → ℕ) (hp' : StrictMono p') (hc' : StrictMono c'), massless P.tr = massless (((fam.tr δ).sub p c hp hc).sub p' c' hp' hc') ∧
        ∃ op D X n o, (∃ r : ℕ, D.a₀ = 1 / (32 * 3 ^ r)) ∧ ScalarInput avg X D ∧ ListConditions n ∧ Recon.Quarter.QuarterConditions P.R n ∧ (if zero then Massless P D o ∧ StageZero P op D X n o else StageOpen P op D X n o)) :
    LatticeGap.Existence ∧ LatticeGap.Final ∧ (zero = true → LatticeGap.FinalMassless) := by
  obtain ⟨x,_,r⟩ := admission zero avg lat hK S h0 hI b rest
  exact ⟨r.existence,final_of_existence r.existence,fun e => (e ▸ r : Carries (fam.tr x) true).axes.massless⟩

end SelectedVacua

#print axioms SelectedVacua.under_budget
