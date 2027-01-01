import NativeStages.Supply
import LatticeCharacter.Existence

/-! Construct existence before invoking the continuum mass gap. Based on the argument of IndexRoot.Final and LatticeCharacter.Existence. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open GoT LatticeGap
open LatticeDag LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.OneMap
open WeightTurn (window window_fixes window_dim)
open NativeDelay (truncate Rising window_small window_cap window_refl window_parity)
open NativeWindow LatticeDag.FieldNodes LatticeDag.Construct LatticeDag.Split LatticeOpen
open LatticeDag.NameList LatticeGap.Xi
namespace NativeStages

open PressureRatio MeasureTheory LatticeDag.Compact LatticeDag.Energy LatticeDag.ChargeWitness GoT.Theory

theorem existence_of_massless_averaged_stages {fam : CouplingFamily} {j l K : ℕ} (lat : Energy.Lattices fam j l) (hK : 0 < K) (S : Energy.Disk fam) {C₁ : ℝ} (h0 : 0 < C₁)
    (hI : fam.lo + 4 * C₁ ≤ fam.hi) (est : PressureRatio.PressureFive S l K C₁) {Q : ℕ → ℝ → Prop}
    (cond : ∀ n, ∀ᵐ δ ∂MeasureTheory.volume.restrict (Energy.cut fam h0 (Recon.room h0 hI)).I, Q n δ)
    (rest : ∀ δ ∈ (Energy.cut fam h0 (Recon.room h0 hI)).I, (∀ n, Q n δ) → ∀ (p c : ℕ → ℕ) (hp : StrictMono p) (hc : StrictMono c), Energy.Choice ((fam.tr δ).sub p c hp hc) →
      BoundsSplit.VacuumLower (tr := (fam.tr δ).sub p c hp hc) (fun i N => S.w δ (p i) (c N)) →
      ∃ (P : Programme) (p' c' : ℕ → ℕ) (hp' : StrictMono p') (hc' : StrictMono c'), massless P.tr = massless (((fam.tr δ).sub p c hp hc).sub p' c' hp' hc') ∧
        ∃ op D X n o, (∃ r : ℕ, D.a₀ = 1 / (32 * 3 ^ r)) ∧ (∃ k, AveragedRenorm X D k) ∧ ListConditions n ∧ Recon.Quarter.QuarterConditions P.R n ∧ Massless P D o ∧ StageZero P op D X n o) : LatticeGap.Existence :=
  LatticeCharacter.existence_of_massless_averaged_character lat hK S h0 hI est cond fun δ hδ hQ p c hp hc ch v => by
    obtain ⟨P, p', c', hp', hc', e, op, D, X, n, o, a, r, l, c, m, t⟩ := rest δ hδ hQ p c hp hc ch v
    obtain ⟨k,hr⟩ := r
    obtain ⟨b,g,mz,u⟩ := t.supply (respect_average hr) c.maps m
    exact ⟨program P b g.2.2,p',c',hp',hc',e,moves (P := P) g.2.2 op,notes D b,
      auxiliary X g.2.2,n,fields o g.2.2,a,⟨_,averaged g hr⟩,l,quarters b c,mz,u.character⟩

end NativeStages

#print axioms NativeStages.existence_of_massless_averaged_stages
