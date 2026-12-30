import PhysicalSector.GridMatch
import PhysicalSector.SelectedInterval

/-! A real coupling window on the actual two grids. The other lattice
estimates and the coefficient comparison are still physical inputs. -/
noncomputable section
open Filter MeasureTheory Set LatticeGap LatticeDag LatticeDag.BoundsSplit
namespace PhysicalSector

variable {fam : CouplingFamily} {u : Bare fam} {j l K : ℕ} {C₁ : ℝ} {G : Grids} {x : ℝ}

def GridSupply (u : Bare fam) (G : Grids) (x : ℝ) : Prop :=
  ∀ (p c : ℕ → ℕ) (hp : StrictMono p) (hc : StrictMono c),
    Energy.Choice ((fam.tr x).sub p c hp hc) →
    VacuumLower (tr := (fam.tr x).sub p c hp hc) (fun i N => u.disk.w x (p i) (c N)) →
    ∃ (P : Programme) (q r : ℕ → ℕ) (hq : StrictMono q) (hr : StrictMono r),
      BoundsSplit.massless P.tr = BoundsSplit.massless (((fam.tr x).sub p c hp hc).sub q r hq hr) ∧
      ∃ op D X n o, (∃ a : ℕ, D.a₀ = 1 / (32 * 3 ^ a)) ∧ FixedWords P op D X n o ∧
        XuGap.Filled.CellSources D (fun i N => u.disk.w x (p (q i)) (c (r N))) ∧
        Estimates P op X n o ∧ G.agrees X x (p ∘ q) (c ∘ r)

theorem grid_sources (hx : x ∈ fam.I) (a : GridSupply u G x)
    {p c : ℕ → ℕ} {hp : StrictMono p} {hc : StrictMono c}
    (ch : Energy.Choice ((fam.tr x).sub p c hp hc))
    (lo : VacuumLower (tr := (fam.tr x).sub p c hp hc) (fun i N => u.disk.w x (p i) (c N)))
    (test : ∃ b > (0 : ℝ), ∀ᶠ i in atTop, ∀ᶠ N in atTop, b ≤ G.reading u (p i) (c N) x) :
    Sources ((fam.tr x).sub p c hp hc) (fun i N => u.disk.w x (p i) (c N)) := by
  obtain ⟨P, q, r, hq, hr, e, op, D, X, n, o, base, data, cells, est, agree⟩ :=
    a p c hp hc ch lo
  obtain ⟨b, hb, large⟩ := test
  have pair := Grids.pair (u := u) (hp := hp.comp hq) (hc := hc.comp hr) hx e agree
    ⟨b, hb, (hq.tendsto_atTop.eventually large).mono fun _ hi => hr.tendsto_atTop.eventually hi⟩
  exact ⟨P, q, r, hq, hr, e, op, D, X, n, o, base,
    data.words (windows_of_twisted pair), cells, est⟩

theorem grid_selected {I : Set ℝ} (lat : Energy.Lattices fam j l) (sub : I ⊆ fam.I)
    (floor : FloorChoice u (G.reading u) I) (supply : ∀ᵐ δ ∂volume.restrict I, GridSupply u G δ) :
    SelectedOn u j l I := by
  obtain ⟨c, hc, all⟩ := floor
  refine ⟨c, hc, ?_⟩
  filter_upwards [all, supply] with δ ⟨hd, p, hp, ch, lo, test⟩ a
  exact ⟨hd, p, hp, ch, lo, obtain_trajectory ((lat.explicit δ).sub hp hc) ch lo
    (grid_sources (sub hd) a ch lo test)⟩

def GridClaim : Prop :=
  ∀ {fam : CouplingFamily} {u : Bare fam} {j l K : ℕ} {C₁ : ℝ}
    {G : Grids}, Energy.Lattices fam j l → 0 < K →
    ∀ (h0 : 0 < C₁) (hI : fam.lo + C₁ < fam.hi), Prices u l K C₁ →
    GridWindows G u (Energy.cut fam h0 hI).I →
    (∀ᵐ δ ∂volume.restrict (Energy.cut fam h0 hI).I, GridSupply u G δ) →
    (∃ a b : ℝ, a < b ∧ Icc a b ⊆ (Energy.cut fam h0 hI).I ∧ SelectedOn u j l (Icc a b)) ∧
    FinalAE ∧ Existence ∧ FinalNonfree ∧ FinalMassless ∧ Final

theorem grid_reduction : GridClaim := by
  intro fam u j l K C₁ G lat hK h0 hI h sample supply
  have mem : (Energy.cut fam h0 hI).I ⊆ fam.I :=
    Icc_subset_Icc (le_add_of_nonneg_right h0.le) le_rfl
  obtain ⟨a, b, lt, sub, floor⟩ := real_choice lat hK h0 hI h (sample.readings h.rate mem).samples
  have obs := grid_selected lat (sub.trans mem) floor (ae_mono (Measure.restrict_mono_set volume sub) supply)
  exact ⟨⟨a, b, lt, sub, obs⟩, obs.targets lt (sub.trans mem)⟩

#print axioms PhysicalSector.GridSupply
#print axioms PhysicalSector.grid_sources
#print axioms PhysicalSector.grid_selected
#print axioms PhysicalSector.GridClaim
#print axioms PhysicalSector.grid_reduction
end PhysicalSector
