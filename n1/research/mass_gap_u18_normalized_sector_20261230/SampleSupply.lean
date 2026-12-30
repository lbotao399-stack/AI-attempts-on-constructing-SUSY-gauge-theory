import PhysicalSector.FixedWords
import PhysicalSector.Root
import PhysicalSector.RealChoice

/-! The fixed-side observation is made with the same per-site scalar
as the filled-cell bound. All restrictions of both indices are explicit. -/
noncomputable section
open Filter MeasureTheory Set LatticeGap LatticeDag LatticeDag.BoundsSplit
namespace PhysicalSector

variable {fam : CouplingFamily} {u : Bare fam} {j l K : ℕ} {C₁ : ℝ}
    {H : ℕ → ℕ → ℝ → ℝ} {x : ℝ} {I : Set ℝ}

def SampleSupply (u : Bare fam) (H : ℕ → ℕ → ℝ → ℝ) (x : ℝ) : Prop :=
  ∀ (p c : ℕ → ℕ) (hp : StrictMono p) (hc : StrictMono c),
    Energy.Choice ((fam.tr x).sub p c hp hc) →
    VacuumLower (tr := (fam.tr x).sub p c hp hc) (fun i N => u.disk.w x (p i) (c N)) →
    ∃ (P : Programme) (q r : ℕ → ℕ) (hq : StrictMono q) (hr : StrictMono r),
      BoundsSplit.massless P.tr = BoundsSplit.massless (((fam.tr x).sub p c hp hc).sub q r hq hr) ∧
      ∃ op D X n o, (∃ a : ℕ, D.a₀ = 1 / (32 * 3 ^ a)) ∧ FixedWords P op D X n o ∧
        XuGap.Filled.CellSources D (fun i N => u.disk.w x (p (q i)) (c (r N))) ∧
        Estimates P op X n o ∧
        (∃ k, SmallMatch X (fun i N => u.disk.w x (p (q i)) (c (r N))) u (c ∘ r) k) ∧
        Marked X (fun i N => u.disk.w x (p (q i)) (c (r N)))
          (fun i N => H (p (q i)) (c (r N)) x)

theorem sample_sources (lat : Energy.Lattices fam j l) (h : Prices u l K C₁)
    (a : SampleSupply u H x) {p c : ℕ → ℕ} {hp : StrictMono p} {hc : StrictMono c}
    (ch : Energy.Choice ((fam.tr x).sub p c hp hc))
    (lo : VacuumLower (tr := (fam.tr x).sub p c hp hc) (fun i N => u.disk.w x (p i) (c N)))
    (test : ∃ b > (0 : ℝ), ∀ᶠ i in atTop, ∀ᶠ N in atTop, b ≤ H (p i) (c N) x) :
    Sources ((fam.tr x).sub p c hp hc) (fun i N => u.disk.w x (p i) (c N)) := by
  obtain ⟨P, q, r, hq, hr, e, op, D, X, n, o, base, data, cells, est, ⟨k, m⟩, val⟩ :=
    a p c hp hc ch lo
  have spacing (N : ℕ) : P.tr.a N = (fam.tr fam.lo).a ((c ∘ r) N) :=
    (congrArg (fun t : Trajectory => t.a N) e).trans (congrFun (fam.a_common x fam.lo) _)
  obtain ⟨b, hb, large⟩ := test
  have pair := fixed_pair lat h spacing m val
    ⟨b, hb, (hq.tendsto_atTop.eventually large).mono fun _ hi => hr.tendsto_atTop.eventually hi⟩
  exact ⟨P, q, r, hq, hr, e, op, D, X, n, o, base,
    data.words (windows_of_twisted pair), cells, est⟩

def SelectedOn (u : Bare fam) (j l : ℕ) (I : Set ℝ) : Prop :=
  ∃ (c : ℕ → ℕ) (hc : StrictMono c), ∀ᵐ δ ∂volume.restrict I, δ ∈ I ∧
    ∃ (p : ℕ → ℕ) (hp : StrictMono p), Energy.Choice ((fam.tr δ).sub p c hp hc) ∧
    VacuumLower (tr := (fam.tr δ).sub p c hp hc) (fun i N => u.disk.w δ (p i) (c N)) ∧
    Obtained ((fam.tr δ).sub p c hp hc) (fun i N => u.disk.w δ (p i) (c N)) j l

theorem observed_interval (lat : Energy.Lattices fam j l) (h : Prices u l K C₁)
    (floor : FloorChoice u H I) (supply : ∀ᵐ δ ∂volume.restrict I, SampleSupply u H δ) :
    SelectedOn u j l I := by
  obtain ⟨c, hc, all⟩ := floor
  refine ⟨c, hc, ?_⟩
  filter_upwards [all, supply] with δ ⟨hd, p, hp, ch, lo, test⟩ a
  exact ⟨hd, p, hp, ch, lo, obtain_trajectory ((lat.explicit δ).sub hp hc) ch lo
    (sample_sources lat h a ch lo test)⟩

#print axioms PhysicalSector.SampleSupply
#print axioms PhysicalSector.sample_sources
#print axioms PhysicalSector.SelectedOn
#print axioms PhysicalSector.observed_interval
end PhysicalSector
